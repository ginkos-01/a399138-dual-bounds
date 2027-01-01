#!/usr/bin/env python3
"""Standalone, zero-dependency pure-Python verifier for OEIS A399138 upper bounds.

Verifies every report in ./upper_bounds/ub_report_n*.json using exact integer
arithmetic only (zero floating-point ops, zero code shared with the solver):
  1. Validates every 2D layer in layers_n{n}.txt (bounds, size 2n, uniqueness,
     exhaustive 2D cross-product check over all C(2n, 3) triples, and D_4 orbits).
  2. Exhaustively checks all 2^n subsets of {0..n-1} to prove that every subset
     of size > certified_F_upper_bound contains an affine/reflected image of a
     listed minimal forbidden pattern -> a(n) <= 2n^2 - (n - certified_F_upper_bound).
  3. Checks completeness_cert.json agrees on layer counts & SAT certification.
  4. Exhaustively verifies every sharpness witness via 3D integer cross products.
  5. Built-in negative tests: confirms sharpness height sets are NOT excluded by
     the forbidden patterns, and confirms adding a point to a sharpness witness
     is rejected.
  6. Independently re-proves all listed forbidden patterns directly from L(n)
     for n <= 9 (for n >= 10, run the companion verify_ub_patterns.cpp).
"""

import glob
import json
import math
import os
import sys


def verify_2d_layer(pts: list[tuple[int, int]], n: int) -> bool:
    if len(pts) != 2 * n or len(set(pts)) != 2 * n:
        return False
    for r, c in pts:
        if not (0 <= r < n and 0 <= c < n):
            return False
    m = len(pts)
    for i in range(m):
        r1, c1 = pts[i]
        for j in range(i + 1, m):
            dr1, dc1 = pts[j][0] - r1, pts[j][1] - c1
            for k in range(j + 1, m):
                dr2, dc2 = pts[k][0] - r1, pts[k][1] - c1
                if dr1 * dc2 - dc1 * dr2 == 0:
                    return False
    return True


def verify_3d_points(pts: list[tuple[int, int, int]], n: int) -> tuple[int, int]:
    """Return (triples_checked, collinear_triples). Raises on bad coords/dups."""
    seen = set()
    for p in pts:
        x, y, z = p
        if not (0 <= x < n and 0 <= y < n and 0 <= z < n):
            raise ValueError(f"3D point out of bounds: {p} for n={n}")
        if p in seen:
            raise ValueError(f"Duplicate 3D point: {p}")
        seen.add(p)
    k = len(pts)
    checked = 0
    bad = 0
    for i in range(k):
        xi, yi, zi = pts[i]
        for j in range(i + 1, k):
            ux, uy, uz = pts[j][0] - xi, pts[j][1] - yi, pts[j][2] - zi
            for t in range(j + 1, k):
                vx, vy, vz = pts[t][0] - xi, pts[t][1] - yi, pts[t][2] - zi
                cx = uy * vz - uz * vy
                cy = uz * vx - ux * vz
                cz = ux * vy - uy * vx
                checked += 1
                if cx == 0 and cy == 0 and cz == 0:
                    bad += 1
    return checked, bad


def d4_orbit_count(layers: list[list[tuple[int, int]]], n: int) -> int:
    seen = set()
    for pts in layers:
        best = None
        for rot in range(4):
            for flip in (0, 1):
                cur = []
                for r, c in pts:
                    rr, cc = r, (n - 1 - c) if flip else c
                    for _ in range(rot):
                        rr, cc = cc, n - 1 - rr
                    cur.append((rr, cc))
                t = tuple(sorted(cur))
                if best is None or t < best:
                    best = t
        seen.add(best)
    return len(seen)


def load_layers(path: str, n: int) -> list[list[tuple[int, int]]]:
    layers = []
    uniq = set()
    with open(path, "r", encoding="utf-8") as f:
        for line_no, raw in enumerate(f, 1):
            line = raw.strip()
            if not line:
                continue
            pts = sorted((int(tok.split(",")[0]), int(tok.split(",")[1])) for tok in line.split())
            if not verify_2d_layer(pts, n):
                raise ValueError(f"{path}:{line_no} invalid 2D NTIL layer")
            key = tuple(pts)
            if key in uniq:
                raise ValueError(f"{path}:{line_no} duplicate 2D NTIL layer")
            uniq.add(key)
            layers.append(pts)
    return layers


def subset_contains_pattern(smask: int, n: int, pat: list[int]) -> bool:
    span = pat[-1]
    if span <= 0:
        return False
    max_c = (n - 1) // span
    for c in range(1, max_c + 1):
        max_t = (n - 1) - c * span
        for t in range(max_t + 1):
            ok = True
            for p in pat:
                if not ((smask >> (t + c * p)) & 1):
                    ok = False
                    break
            if ok:
                return True
            ok = True
            for p in pat:
                if not ((smask >> (t + c * (span - p))) & 1):
                    ok = False
                    break
            if ok:
                return True
    return False


def max_surviving_subset_size(n: int, patterns: list[list[int]]) -> int:
    # Exhaustive check over all 2^n subsets (exact integer bitmasks).
    best = 0
    for smask in range(1, 1 << n):
        sz = smask.bit_count()
        if sz <= best:
            continue
        killed = False
        for p in patterns:
            if subset_contains_pattern(smask, n, p):
                killed = True
                break
        if not killed:
            best = sz
    return best


def forbid_mid_mask(p0, p2, a: int, b: int, n: int) -> int:
    s = a + b
    f = 0
    for r0, c0 in p0:
        br0, bc0 = b * r0, b * c0
        for r2, c2 in p2:
            sr = br0 + a * r2
            sc = bc0 + a * c2
            if sr % s == 0 and sc % s == 0:
                f |= 1 << ((sr // s) * n + (sc // s))
    return f


def recheck_pattern_python(layers, masks, n: int, pat: list[int]) -> bool:
    """Return True iff pat is FORBIDDEN (0 valid assignments over L(n))."""
    k = len(pat)
    M = len(layers)
    if k == 3:
        d1 = pat[1] - pat[0]
        d2 = pat[2] - pat[1]
        g = math.gcd(d1, d2)
        a, b = d1 // g, d2 // g
        for i0 in range(M):
            for i2 in range(M):
                fm = forbid_mid_mask(layers[i0], layers[i2], a, b, n)
                for i1 in range(M):
                    if (masks[i1] & fm) == 0:
                        return False
        return True
    # General recursive exact check (used only for small n <= 9 in pure Python)
    # Build pairwise forbidden check on full stack
    def dfs(idx: int, chosen: list[int]) -> bool:
        if idx == k:
            return True
        if idx >= 2:
            fm = 0
            ht = pat[idx]
            for i in range(idx):
                for j in range(i + 1, idx):
                    ha, hb = pat[i], pat[j]
                    # ht > hb > ha
                    d1, d2 = hb - ha, ht - hb
                    g = math.gcd(d1, d2)
                    a, b = d1 // g, d2 // g
                    s = a + b
                    for r0, c0 in layers[chosen[i]]:
                        br0, bc0 = b * r0, b * c0
                        for r1, c1 in layers[chosen[j]]:
                            nr = s * r1 - br0
                            nc = s * c1 - bc0
                            if 0 <= nr < a * n and nr % a == 0 and 0 <= nc < a * n and nc % a == 0:
                                fm |= 1 << ((nr // a) * n + (nc // a))
            for cand in range(M):
                if (masks[cand] & fm) == 0:
                    chosen.append(cand)
                    if dfs(idx + 1, chosen):
                        return True
                    chosen.pop()
            return False
        for cand in range(M):
            chosen.append(cand)
            if dfs(idx + 1, chosen):
                return True
            chosen.pop()
        return False
    return not dfs(0, [])


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    ub_dir = os.path.join(here, "upper_bounds")
    reports = sorted(
        glob.glob(os.path.join(ub_dir, "ub_report_n*.json")),
        key=lambda p: int(os.path.basename(p).split("_n")[1].split(".")[0]),
    )
    if not reports:
        print("ERROR: no ub_report_n*.json found under upper_bounds/", file=sys.stderr)
        return 1

    cert_path = os.path.join(ub_dir, "completeness_cert.json")
    certs = {}
    if os.path.exists(cert_path):
        with open(cert_path, "r", encoding="utf-8") as f:
            certs = json.load(f)

    print(
        f"{'n':>3} | {'|L(n)|':>6} | {'D4':>4} | {'SAT':>9} | {'F_ub':>4} | "
        f"{'exact':>5} | {'a(n)<=':>6} | {'2n^2':>4} | {'pats':>4} | {'status':>6}"
    )
    print("-" * 82)

    all_ok = True
    for rpath in reports:
        with open(rpath, "r", encoding="utf-8") as f:
            rep = json.load(f)
        n = rep["n"]
        layers_path = os.path.join(ub_dir, f"layers_n{n}.txt")
        layers = load_layers(layers_path, n)
        if len(layers) != rep["num_layers"]:
            raise ValueError(f"n={n}: layer count mismatch")
        orbits = d4_orbit_count(layers, n)
        if orbits != rep["num_d4_orbits"]:
            raise ValueError(f"n={n}: D4 orbit count mismatch")

        pats = rep["minimal_forbidden_patterns"]
        for pat in pats:
            if len(pat) < 3 or any(pat[i] >= pat[i + 1] for i in range(len(pat) - 1)):
                raise ValueError(f"n={n}: pattern {pat} is not strictly increasing of length >= 3")
        surv = max_surviving_subset_size(n, pats)
        if surv != rep["certified_F_upper_bound"]:
            raise ValueError(
                f"n={n}: subset-exclusion check gives F_ub={surv}, report claims {rep['certified_F_upper_bound']}"
            )
        expected_ub = 2 * n * n - (n - surv)
        if expected_ub != rep["upper_bound"]:
            raise ValueError(f"n={n}: upper_bound mismatch {expected_ub} != {rep['upper_bound']}")

        # Completeness cert status
        sat_str = "MISSING"
        if str(n) in certs:
            c = certs[str(n)]
            if (
                c.get("status") == "CERTIFIED_COMPLETE"
                and c.get("num_layers") == len(layers)
                and (c.get("positive_control") == "PASS" or c.get("exact_set_match") is True)
            ):
                m = c.get("method", "")
                sat_str = "SAT_UNSAT" if "kissat" in m else "COL_ENUM"
            else:
                sat_str = c.get("status", "FAIL")
                all_ok = False
        else:
            all_ok = False

        # Re-verify forbidden patterns in pure Python for n <= 9
        if n <= 9:
            masks = [sum(1 << (r * n + c) for r, c in pts) for pts in layers]
            for pat in pats:
                if not recheck_pattern_python(layers, masks, n, pat):
                    raise ValueError(f"n={n}: pure-Python recheck REFUTED forbidden pattern {pat}!")

        # Verify sharpness witness + negative tests
        wit = rep.get("sharpness_witness")
        if wit is not None:
            pts3 = [tuple(p) for p in wit["points"]]
            hs = wit["heights"]
            if len(pts3) != len(hs) * 2 * n:
                raise ValueError(f"n={n}: sharpness witness point count mismatch")
            z_counts: dict[int, int] = {}
            for _, _, z in pts3:
                z_counts[z] = z_counts.get(z, 0) + 1
            expected_z = {h: 2 * n for h in hs}
            if z_counts != expected_z:
                raise ValueError(
                    f"n={n}: sharpness witness z-layer counts {z_counts} != expected {expected_z}"
                )
            checked, bad = verify_3d_points(pts3, n)
            if bad != 0:
                raise ValueError(f"n={n}: sharpness witness has {bad} collinear triples!")
            # Negative test 1: sharpness height set must NOT be killed by pats
            hmask = sum(1 << z for z in hs)
            for pat in pats:
                if subset_contains_pattern(hmask, n, pat):
                    raise ValueError(f"n={n}: sharpness heights {hs} falsely killed by {pat}!")
            # Negative test 2: adding 1 unused point on an occupied layer must fail
            used = set(pts3)
            z0 = hs[0]
            extra = next((r, c, z0) for r in range(n) for c in range(n) if (r, c, z0) not in used)
            _, neg_bad = verify_3d_points(pts3 + [extra], n)
            if neg_bad == 0:
                raise ValueError(f"n={n}: negative test FAILED (extra point on full layer not rejected)!")

        exact_str = "EXACT" if rep["F_max_exact"] else "UB"
        print(
            f"{n:>3} | {len(layers):>6} | {orbits:>4} | {sat_str:>9} | {surv:>4} | "
            f"{exact_str:>5} | {rep['upper_bound']:>6} | {rep['trivial_upper_bound']:>4} | "
            f"{len(pats):>4} | {'PASS':>6}"
        )

    print("-" * 82)
    if not all_ok:
        print("WARNING: one or more n values lack CERTIFIED completeness certification status.", file=sys.stderr)
        return 1
    print("OVERALL: ALL UPPER-BOUND CHECKS, LAYER AUDITS, SHARPNESS WITNESSES & NEGATIVE TESTS PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
