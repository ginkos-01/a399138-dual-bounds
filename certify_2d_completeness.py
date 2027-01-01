#!/usr/bin/env python3
"""Independently certify completeness of enumerated 2n-point 2D NTIL layers L(n)
using Kissat SAT blocking-clause UNSAT proofs (plus optional row-0 pair sharding).

This shares NO code with full_layer_ub.cpp: CNF constraints are built directly
from the mathematical definition (exact 2D integer cross product == 0 for every
collinear triple, and >= 2 points per row via sound implication-chain counter).
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time


def load_and_verify_layers(path: str, n: int) -> list[list[tuple[int, int]]]:
    layers = []
    seen = set()
    with open(path, "r", encoding="utf-8") as f:
        for line_no, raw in enumerate(f, 1):
            line = raw.strip()
            if not line:
                continue
            pts = []
            for tok in line.split():
                rs, cs = tok.split(",")
                r, c = int(rs), int(cs)
                if not (0 <= r < n and 0 <= c < n):
                    raise ValueError(f"{path}:{line_no} out of bounds {(r, c)}")
                pts.append((r, c))
            if len(pts) != 2 * n or len(set(pts)) != 2 * n:
                raise ValueError(f"{path}:{line_no} invalid size/duplicates")
            # Exact 2D cross product check
            for i in range(len(pts)):
                r1, c1 = pts[i]
                for j in range(i + 1, len(pts)):
                    dr1, dc1 = pts[j][0] - r1, pts[j][1] - c1
                    for k in range(j + 1, len(pts)):
                        dr2, dc2 = pts[k][0] - r1, pts[k][1] - c1
                        if dr1 * dc2 - dc1 * dr2 == 0:
                            raise ValueError(f"{path}:{line_no} collinear triple {pts[i]}, {pts[j]}, {pts[k]}")
            key = tuple(sorted(pts))
            if key in seen:
                raise ValueError(f"{path}:{line_no} duplicate layer")
            seen.add(key)
            layers.append(list(key))
    return layers


def build_base_cnf(n: int) -> tuple[int, list[list[int]]]:
    """Return (num_vars, clauses) encoding 2n-point 2D NTIL on [0..n-1]^2."""
    # Grid vars: 1 .. n*n
    nvars = n * n
    clauses: list[list[int]] = []

    def var(r: int, c: int) -> int:
        return r * n + c + 1

    # 1. Every collinear triple forbidden (covers row <= 2, col <= 2, all slopes)
    for r1 in range(n):
        for c1 in range(n):
            v1 = var(r1, c1)
            for r2 in range(r1, n):
                c2_start = c1 + 1 if r2 == r1 else 0
                for c2 in range(c2_start, n):
                    dr = r2 - r1
                    dc = c2 - c1
                    g = math.gcd(dr, abs(dc))
                    sr, sc = dr // g, dc // g
                    v2 = var(r2, c2)
                    # Only emit ordered triples (p1 < p2 < p3)
                    r3, c3 = r2 + sr, c2 + sc
                    while 0 <= r3 < n and 0 <= c3 < n:
                        clauses.append([-v1, -v2, -var(r3, c3)])
                        r3 += sr
                        c3 += sc

    # 2. Every row has at least 2 points (sound implication counter)
    # a[i] -> exists j<=i with x_j ; b[i] -> exists j<k<=i with x_j & x_k
    for r in range(n):
        xs = [var(r, c) for c in range(n)]
        a = [nvars + 1 + i for i in range(n)]
        b = [nvars + 1 + n + i for i in range(n)]
        nvars += 2 * n
        clauses.append([-a[0], xs[0]])
        clauses.append([-b[0]])
        for i in range(1, n):
            clauses.append([-a[i], a[i - 1], xs[i]])
            clauses.append([-b[i], b[i - 1], a[i - 1]])
            clauses.append([-b[i], b[i - 1], xs[i]])
        clauses.append([b[n - 1]])

    return nvars, clauses


def write_dimacs(path: str, nvars: int, clauses: list[list[int]], extra: list[list[int]] = None):
    total = len(clauses) + (len(extra) if extra else 0)
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"p cnf {nvars} {total}\n")
        for cl in clauses:
            f.write(" ".join(str(l) for l in cl) + " 0\n")
        if extra:
            for cl in extra:
                f.write(" ".join(str(l) for l in cl) + " 0\n")


def run_kissat(kissat_bin: str, cnf_path: str, timeout_s: float) -> tuple[str, str]:
    try:
        proc = subprocess.run(
            [kissat_bin, cnf_path],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", ""
    if proc.returncode == 10:
        return "SAT", proc.stdout
    if proc.returncode == 20:
        return "UNSAT", proc.stdout
    return f"ERR({proc.returncode})", proc.stdout + proc.stderr


def run_kissat_model(kissat_bin: str, cnf_path: str, timeout_s: float) -> tuple[str, list[int]]:
    try:
        proc = subprocess.run(
            [kissat_bin, cnf_path],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", []
    if proc.returncode == 10:
        lits = []
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                lits.extend(int(x) for x in line[2:].split() if int(x) != 0)
        return "SAT", lits
    if proc.returncode == 20:
        return "UNSAT", []
    return f"ERR({proc.returncode})", []


def _solve_shard(args):
    kissat_bin, n, nvars, base_clauses, layers_in_shard, c1, c2, timeout_s = args
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        cnf_path = tf.name
    try:
        extra = [[c1 + 1], [c2 + 1]]
        for pts in layers_in_shard:
            extra.append([-(r * n + c + 1) for r, c in pts])
        write_dimacs(cnf_path, nvars, base_clauses, extra)
        status, _ = run_kissat(kissat_bin, cnf_path, timeout_s)
        return (c1, c2), status, len(layers_in_shard)
    finally:
        if os.path.exists(cnf_path):
            os.remove(cnf_path)


def certify_one(kissat_bin: str, n: int, ub_dir: str, timeout_s: float, workers: int) -> dict:
    t0 = time.time()
    layers_path = os.path.join(ub_dir, f"layers_n{n}.txt")
    layers = load_and_verify_layers(layers_path, n)
    layer_set = {tuple(pts) for pts in layers}
    nvars, base_clauses = build_base_cnf(n)

    # Positive control: verify Kissat finds a valid member of L(n) when unblocked
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        pos_cnf = tf.name
    try:
        write_dimacs(pos_cnf, nvars, base_clauses)
        pstat, lits = run_kissat_model(kissat_bin, pos_cnf, 30.0)
        if pstat != "SAT":
            raise RuntimeError(f"n={n}: positive control failed ({pstat})")
        pos_pts = tuple(sorted(((v - 1) // n, (v - 1) % n) for v in lits if 1 <= v <= n * n))
        if len(pos_pts) != 2 * n or pos_pts not in layer_set:
            raise RuntimeError(f"n={n}: positive control model not in L(n) (size={len(pos_pts)})")
    finally:
        if os.path.exists(pos_cnf):
            os.remove(pos_cnf)

    # Try single-shot Kissat first only for n <= 10
    method = "single_shot_kissat"
    shard_count = 1
    if n <= 10:
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
            blk_cnf = tf.name
        try:
            blocking = [[-(r * n + c + 1) for r, c in pts] for pts in layers]
            write_dimacs(blk_cnf, nvars, base_clauses, blocking)
            stat, _ = run_kissat(kissat_bin, blk_cnf, timeout_s)
        finally:
            if os.path.exists(blk_cnf):
                os.remove(blk_cnf)
        if stat == "UNSAT":
            return {
                "n": n,
                "num_layers": len(layers),
                "nvars": nvars,
                "base_clauses": len(base_clauses),
                "positive_control": "PASS",
                "method": method,
                "shards": 1,
                "status": "CERTIFIED_COMPLETE",
                "elapsed_s": round(time.time() - t0, 3),
            }
        # Fallback to row-0 sharding if timeout

    # Row-0 pair sharding: disjoint & exhaustive over all C(n, 2) pairs
    method = "row0_sharded_kissat"
    buckets = {}
    for c1 in range(n):
        for c2 in range(c1 + 1, n):
            buckets[(c1, c2)] = []
    for pts in layers:
        r0_cols = tuple(sorted(c for r, c in pts if r == 0))
        if len(r0_cols) != 2:
            raise RuntimeError(f"n={n}: layer missing exact 2 pts in row 0: {r0_cols}")
        buckets[r0_cols].append(pts)

    shard_count = len(buckets)
    tasks = [
        (kissat_bin, n, nvars, base_clauses, buckets[(c1, c2)], c1, c2, timeout_s)
        for (c1, c2) in sorted(buckets.keys())
    ]
    failed = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_solve_shard, t) for t in tasks]
        for fut in as_completed(futs):
            pair, st, cnt = fut.result()
            if st != "UNSAT":
                failed.append((pair, st, cnt))
    if failed:
        return {
            "n": n,
            "num_layers": len(layers),
            "nvars": nvars,
            "base_clauses": len(base_clauses),
            "positive_control": "PASS",
            "method": method,
            "shards": shard_count,
            "status": "INCOMPLETE",
            "failed_shards": [{"pair": list(p), "status": s, "blocked": c} for p, s, c in failed],
            "elapsed_s": round(time.time() - t0, 3),
        }
    return {
        "n": n,
        "num_layers": len(layers),
        "nvars": nvars,
        "base_clauses": len(base_clauses),
        "positive_control": "PASS",
        "method": method,
        "shards": shard_count,
        "status": "CERTIFIED_COMPLETE",
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    default_kissat = shutil.which("kissat") or "/home/antigravity/no3in/bin/kissat"
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", type=str, required=True, help="Comma-separated n values, e.g. 8,9,10,11")
    ap.add_argument("--kissat", type=str, default=default_kissat, help="Path to kissat executable")
    ap.add_argument("--ub-dir", type=str, default="./upper_bounds")
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", type=str, default="./upper_bounds/completeness_cert.json")
    args = ap.parse_args()

    if not os.path.isfile(args.kissat) or not os.access(args.kissat, os.X_OK):
        raise SystemExit(f"ERROR: kissat executable not found or not executable: {args.kissat}")

    ns = [int(x) for x in args.ns.split(",") if x.strip()]
    results = {}
    if os.path.exists(args.out):
        with open(args.out, "r", encoding="utf-8") as f:
            results = json.load(f)

    for n in ns:
        print(f"[certify n={n}] starting (kissat={args.kissat})...", flush=True)
        res = certify_one(args.kissat, n, args.ub_dir, args.timeout, args.workers)
        results[str(n)] = res
        print(
            f"[certify n={n}] {res['status']} via {res['method']} "
            f"(shards={res['shards']}, layers={res['num_layers']}, {res['elapsed_s']}s)",
            flush=True,
        )
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(results, f, indent=2, sort_keys=True)


if __name__ == "__main__":
    main()
