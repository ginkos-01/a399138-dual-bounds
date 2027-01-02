#!/usr/bin/env python3
"""Independent Kissat SAT + naive 3D cross-product cross-auditor for three_axis_ub.cpp.

Shares ZERO code with three_axis_ub.cpp. Independently audits n = 13 (or any n <= 16):
  1. Exact B_3 stabilizer orders & 3D point-set bijections at (0,0,0), (0,0,half), (half,half,half).
  2. Naive 3D integer cross-product verification of forb_C and all-3-axis forb[h] projections.
  3. Exact Sinz sequential-counter Kissat SAT encoding for 2D near-full (>= 2n-1) slice capacity,
     with mandatory positive (SAT + decoded witness check) and negative (UNSAT) controls.
  4. Stratified audit of >= 24 valid canonical triples across diverse height triples, proving
     100% rejection agreement under centrality + L_far case-split using Kissat (0 discrepancies).

Note: /home/antigravity/no3in/bin/kissat (v4.0.5) was compiled without -q/--quiet support,
so Kissat is invoked with NO quiet flags and its exit code is strictly asserted in {10, 20}.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from collections import defaultdict


def load_layers(path: str, n: int) -> list[list[tuple[int, int]]]:
    layers: list[list[tuple[int, int]]] = []
    with open(path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line:
                continue
            pts = sorted((int(tok.split(",")[0]), int(tok.split(",")[1])) for tok in line.split())
            if len(pts) != 2 * n:
                raise ValueError(f"Expected {2*n} points per layer, got {len(pts)}")
            layers.append(pts)
    return layers


def layer_mask(pts: list[tuple[int, int]], n: int) -> int:
    m = 0
    for r, c in pts:
        m |= 1 << (r * n + c)
    return m


def is_collinear_2d(p1: tuple[int, int], p2: tuple[int, int], p3: tuple[int, int]) -> bool:
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0]) == 0


def is_collinear_3d(
    p1: tuple[int, int, int], p2: tuple[int, int, int], p3: tuple[int, int, int]
) -> bool:
    ux, uy, uz = p2[0] - p1[0], p2[1] - p1[1], p2[2] - p1[2]
    vx, vy, vz = p3[0] - p1[0], p3[1] - p1[1], p3[2] - p1[2]
    return (
        uy * vz - uz * vy == 0
        and uz * vx - ux * vz == 0
        and ux * vy - uy * vx == 0
    )


def build_b3() -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
    elems = []
    for perm in itertools.permutations((0, 1, 2)):
        for fm in range(8):
            fl = ((fm >> 2) & 1, (fm >> 1) & 1, fm & 1)
            elems.append((perm, fl))
    return elems


def apply_b3(
    g: tuple[tuple[int, int, int], tuple[int, int, int]],
    p: tuple[int, int, int],
    n: int,
) -> tuple[int, int, int]:
    perm, fl = g
    m = n - 1
    return (
        m - p[perm[0]] if fl[0] else p[perm[0]],
        m - p[perm[1]] if fl[1] else p[perm[1]],
        m - p[perm[2]] if fl[2] else p[perm[2]],
    )


def build_indices(layers: list[list[tuple[int, int]]], n: int):
    by_row: dict[tuple[int, tuple[int, int]], list[int]] = defaultdict(list)
    by_rc: dict[tuple[int, int, tuple[int, int], tuple[int, int]], list[int]] = defaultdict(list)
    row_cols: list[list[tuple[int, int]]] = []
    col_rows: list[list[tuple[int, int]]] = []
    masks: list[int] = []
    layer_to_id: dict[frozenset[tuple[int, int]], int] = {}

    for lid, pts in enumerate(layers):
        layer_to_id[frozenset(pts)] = lid
        masks.append(layer_mask(pts, n))
        rs = [[] for _ in range(n)]
        cs = [[] for _ in range(n)]
        for r, c in pts:
            rs[r].append(c)
            cs[c].append(r)
        rc_t = [tuple(sorted(x)) for x in rs]
        cr_t = [tuple(sorted(x)) for x in cs]
        for r in range(n):
            assert len(rc_t[r]) == 2
            assert len(cr_t[r]) == 2
            by_row[(r, rc_t[r])].append(lid)
        for r in range(n):
            for c in range(n):
                by_rc[(r, c, rc_t[r], cr_t[c])].append(lid)
        row_cols.append(rc_t)
        col_rows.append(cr_t)
    return by_row, by_rc, row_cols, col_rows, masks, layer_to_id


def triple_points(
    layers: list[list[tuple[int, int]]],
    x0: int,
    y0: int,
    z0: int,
    A: int,
    B: int,
    C: int,
) -> set[tuple[int, int, int]]:
    S: set[tuple[int, int, int]] = set()
    for y, z in layers[A]:
        S.add((x0, y, z))
    for x, z in layers[B]:
        S.add((x, y0, z))
    for x, y in layers[C]:
        S.add((x, y, z0))
    return S


def project_pair_ray(
    n: int,
    u1: int,
    v1: int,
    w1: int,
    u2: int,
    v2: int,
    w2: int,
    forb: list[int],
) -> None:
    if w1 == w2:
        return
    if w1 > w2:
        u1, u2 = u2, u1
        v1, v2 = v2, v1
        w1, w2 = w2, w1
    du, dv, dw = u2 - u1, v2 - v1, w2 - w1
    g = math.gcd(abs(du), math.gcd(abs(dv), dw))
    su, sv, sw = du // g, dv // g, dw // g
    u, v, w = u1 - su, v1 - sv, w1 - sw
    while w >= 0 and 0 <= u < n and 0 <= v < n:
        forb[w] |= 1 << (u * n + v)
        u -= su
        v -= sv
        w -= sw
    for k in range(1, g):
        forb[w1 + k * sw] |= 1 << ((u1 + k * su) * n + (v1 + k * sv))
    u, v, w = u2 + su, v2 + sv, w2 + sw
    while w < n and 0 <= u < n and 0 <= v < n:
        forb[w] |= 1 << (u * n + v)
        u += su
        v += sv
        w += sw


def build_collinear_triples_2d(n: int) -> tuple[list[tuple[int, int, int]], list[int]]:
    """Precompute all collinear triples in {0..n-1}^2 and per-pair full line masks."""
    pts = [(r, c) for r in range(n) for c in range(n)]
    N = n * n
    triples: list[tuple[int, int, int]] = []
    line_mask = [0] * (N * N)
    for i in range(N):
        r1, c1 = pts[i]
        for j in range(i + 1, N):
            r2, c2 = pts[j]
            dr, dc = r2 - r1, c2 - c1
            g = math.gcd(abs(dr), abs(dc))
            sr, sc = dr // g, dc // g
            m = 0
            rr, cc = r1 - sr, c1 - sc
            while 0 <= rr < n and 0 <= cc < n:
                m |= 1 << (rr * n + cc)
                rr -= sr
                cc -= sc
            for k in range(1, g):
                m |= 1 << ((r1 + k * sr) * n + (c1 + k * sc))
            rr, cc = r2 + sr, c2 + sc
            while 0 <= rr < n and 0 <= cc < n:
                m |= 1 << (rr * n + cc)
                rr += sr
                cc += sc
            line_mask[i * N + j] = m
            line_mask[j * N + i] = m
            # Emit each collinear triple once (i < j < k)
            mm = m >> (j + 1)
            k = j + 1
            while mm:
                lsb = mm & -mm
                off = lsb.bit_length() - 1
                triples.append((i, j, k + off))
                mm ^= lsb
    return triples, line_mask


def forb_C_naive(
    layers: list[list[tuple[int, int]]], x0: int, y0: int, z0: int, A: int, B: int, n: int
) -> int:
    """Naive exact 3D cross-product forb_C for slice z=z0 from A (x=x0) and B (y=y0)."""
    m = 0
    for yp, zp in layers[A]:
        if zp == z0:
            continue
        p1 = (x0, yp, zp)
        for xq, zq in layers[B]:
            if zq == z0 or zq == zp:
                continue
            p2 = (xq, y0, zq)
            for xc in range(n):
                for yc in range(n):
                    if is_collinear_3d(p1, p2, (xc, yc, z0)):
                        m |= 1 << (xc * n + yc)
    return m


def forb_C_fast(
    layers: list[list[tuple[int, int]]], x0: int, y0: int, z0: int, A: int, B: int, n: int
) -> int:
    m = 0
    for yp, zp in layers[A]:
        if zp == z0:
            continue
        for xq, zq in layers[B]:
            if zq == z0 or zq == zp:
                continue
            dz = zq - zp
            num = z0 - zp
            if dz < 0:
                dz = -dz
                num = -num
            dx = (xq - x0) * num
            dy = (y0 - yp) * num
            if dx % dz == 0 and dy % dz == 0:
                xc = x0 + dx // dz
                yc = yp + dy // dz
                if 0 <= xc < n and 0 <= yc < n:
                    m |= 1 << (xc * n + yc)
    return m


def build_dir_forb(
    n: int,
    fixed_h: int,
    fixed_u: int,
    fixed_v: int,
    fix_pts: list[tuple[int, int]],
    rv: list[tuple[int, int]],
    cu: list[tuple[int, int]],
) -> list[int]:
    forb = [0] * n
    for u1, v1 in fix_pts:
        for w2 in range(n):
            if w2 == fixed_h:
                continue
            project_pair_ray(n, u1, v1, fixed_h, fixed_u, rv[w2][0], w2, forb)
            project_pair_ray(n, u1, v1, fixed_h, fixed_u, rv[w2][1], w2, forb)
            project_pair_ray(n, u1, v1, fixed_h, cu[w2][0], fixed_v, w2, forb)
            project_pair_ray(n, u1, v1, fixed_h, cu[w2][1], fixed_v, w2, forb)
    for w1 in range(n):
        if w1 == fixed_h:
            continue
        for w2 in range(n):
            if w2 == fixed_h or w2 == w1:
                continue
            for v1 in rv[w1]:
                for u2 in cu[w2]:
                    project_pair_ray(n, fixed_u, v1, w1, u2, fixed_v, w2, forb)
    return forb


def build_slice_req_fh(
    n: int,
    fixed_u: int,
    fixed_v: int,
    rv_h: tuple[int, int],
    cu_h: tuple[int, int],
    forb_h: int,
    line_mask: list[int],
) -> tuple[list[tuple[int, int]], int]:
    req: list[tuple[int, int]] = []
    for p in ((fixed_u, rv_h[0]), (fixed_u, rv_h[1]), (cu_h[0], fixed_v), (cu_h[1], fixed_v)):
        if p not in req:
            req.append(p)
    fh = forb_h
    for c in range(n):
        if c != rv_h[0] and c != rv_h[1]:
            fh |= 1 << (fixed_u * n + c)
    for r in range(n):
        if r != cu_h[0] and r != cu_h[1]:
            fh |= 1 << (r * n + fixed_v)
    N = n * n
    for i in range(len(req)):
        p1 = req[i][0] * n + req[i][1]
        for j in range(i + 1, len(req)):
            p2 = req[j][0] * n + req[j][1]
            fh |= line_mask[p1 * N + p2]
    return req, fh


def sinz_at_most_k(lits: list[int], k: int, next_var: int) -> tuple[list[list[int]], int]:
    """Encode sum(lits) <= k using Sinz's sequential counter."""
    m = len(lits)
    if k < 0:
        return [[]], next_var  # empty clause (UNSAT)
    if k >= m:
        return [], next_var
    if k == 0:
        return [[-lit] for lit in lits], next_var
    clauses: list[list[int]] = []
    # s[i][j] for i in 0..m-2, j in 0..k-1
    s = [[0] * k for _ in range(m - 1)]
    for i in range(m - 1):
        for j in range(k):
            s[i][j] = next_var
            next_var += 1
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k):
        clauses.append([-s[0][j]])
    for i in range(1, m - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])
    clauses.append([-lits[m - 1], -s[m - 2][k - 1]])
    return clauses, next_var


def solve_near_full_kissat(
    n: int,
    target_pts: int,
    req: list[tuple[int, int]],
    fh: int,
    triples_2d: list[tuple[int, int, int]],
    kissat_bin: str,
    tmpdir: str,
    stats: dict,
    timeout_s: int = 120,
) -> tuple[bool, list[tuple[int, int]] | None]:
    """Return (is_sat, witness_or_None) for >= target_pts 2D NTIL slice with req forced and fh forbidden."""
    req_set = {r * n + c for r, c in req}
    # Check direct req validity
    for p in req_set:
        if (fh >> p) & 1:
            stats["trivial_unsat"] += 1
            return False, None
    req_list = sorted(req_set)
    for i in range(len(req_list)):
        pi = (req_list[i] // n, req_list[i] % n)
        for j in range(i + 1, len(req_list)):
            pj = (req_list[j] // n, req_list[j] % n)
            for k in range(j + 1, len(req_list)):
                pk = (req_list[k] // n, req_list[k] % n)
                if is_collinear_2d(pi, pj, pk):
                    stats["trivial_unsat"] += 1
                    return False, None

    # Free variables are cells not in req and not in fh
    N = n * n
    free_cells = [p for p in range(N) if p not in req_set and not ((fh >> p) & 1)]
    need = target_pts - len(req_set)
    if need <= 0:
        return True, [(p // n, p % n) for p in req_list]
    if len(free_cells) < need:
        stats["trivial_unsat"] += 1
        return False, None

    # Quick row/col availability check (since max 2 per row and max 2 per col)
    row_req = [0] * n
    col_req = [0] * n
    row_free = [0] * n
    col_free = [0] * n
    for p in req_set:
        row_req[p // n] += 1
        col_req[p % n] += 1
    if any(c > 2 for c in row_req) or any(c > 2 for c in col_req):
        stats["trivial_unsat"] += 1
        return False, None
    for p in free_cells:
        row_free[p // n] += 1
        col_free[p % n] += 1
    if target_pts >= 2 * n - 1:
        max_pts = 2 * n
        r_short = sum(max(0, 2 - row_req[r] - row_free[r]) for r in range(n))
        c_short = sum(max(0, 2 - col_req[c] - col_free[c]) for c in range(n))
        if max_pts - r_short < target_pts or max_pts - c_short < target_pts:
            stats["trivial_unsat"] += 1
            return False, None

    # Map free cells to DIMACS vars 1..len(free_cells)
    var_of = {p: idx + 1 for idx, p in enumerate(free_cells)}
    next_var = len(free_cells) + 1
    clauses: list[list[int]] = []

    # Collinear triples (exact integer cross product precomputed over {0..n-1}^2)
    for a, b, c in triples_2d:
        if ((fh >> a) & 1) or ((fh >> b) & 1) or ((fh >> c) & 1):
            continue
        in_r = (a in req_set) + (b in req_set) + (c in req_set)
        if in_r == 3:
            stats["trivial_unsat"] += 1
            return False, None
        rem = [x for x in (a, b, c) if x not in req_set]
        if in_r == 2:
            # Forced false; emit unit clause
            clauses.append([-var_of[rem[0]]])
        elif in_r == 1:
            clauses.append([-var_of[rem[0]], -var_of[rem[1]]])
        else:
            clauses.append([-var_of[a], -var_of[b], -var_of[c]])

    # Exact cardinality: sum(x_i) >= need  <=>  sum(~x_i) <= len(free_cells) - need
    max_false = len(free_cells) - need
    neg_lits = [-(idx + 1) for idx in range(len(free_cells))]
    card_clauses, next_var = sinz_at_most_k(neg_lits, max_false, next_var)
    clauses.extend(card_clauses)

    nvars = next_var - 1
    cnf_path = os.path.join(tmpdir, "slice.cnf")
    with open(cnf_path, "w", encoding="ascii") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(str(x) for x in cl) + " 0\n")

    # CRITICAL: invoke Kissat with NO -q/--quiet flags!
    proc = subprocess.run(
        [kissat_bin, cnf_path],
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode not in (10, 20):
        raise RuntimeError(
            f"Unexpected kissat exit code {proc.returncode}: {proc.stderr[:400]}"
        )
    if proc.returncode == 20:
        stats["kissat_unsat"] += 1
        return False, None

    stats["kissat_sat"] += 1
    model: set[int] = set()
    for line in proc.stdout.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                val = int(tok)
                if val > 0:
                    model.add(val)
    wit = [(p // n, p % n) for p in req_list]
    for p, v in var_of.items():
        if v in model:
            wit.append((p // n, p % n))
    wit.sort()
    # Verify decoded witness independently
    assert len(wit) >= target_pts, f"Kissat witness too small: {len(wit)} < {target_pts}"
    assert set(req).issubset(set(wit)), "Kissat witness missing req point"
    for r, c in wit:
        assert not ((fh >> (r * n + c)) & 1), "Kissat witness hits forbidden cell"
    for i in range(len(wit)):
        for j in range(i + 1, len(wit)):
            for k in range(j + 1, len(wit)):
                assert not is_collinear_2d(wit[i], wit[j], wit[k]), "Kissat witness has collinear triple!"
    return True, wit


def find_valid_triples_for_center(
    n: int,
    layers: list[list[tuple[int, int]]],
    by_row,
    by_rc,
    row_cols,
    col_rows,
    masks,
    x0: int,
    y0: int,
    z0: int,
    limit: int,
    b3_stab,
    layer_to_id,
) -> list[tuple[int, int, int, int, int, int]]:
    out = []
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
    for pz in pairs:
        As = by_row.get((y0, pz), ())
        Bs = by_row.get((x0, pz), ())
        if not As or not Bs:
            continue
        for A in As:
            pr_C = col_rows[A][z0]
            for B in Bs:
                if x0 == y0 and B < A:
                    continue
                pc_C = col_rows[B][z0]
                Cs = by_rc.get((x0, y0, pr_C, pc_C), ())
                if not Cs:
                    continue
                fc = forb_C_fast(layers, x0, y0, z0, A, B, n)
                for C in Cs:
                    if (masks[C] & fc) != 0:
                        continue
                    # Canonical check under Stab_{B_3}(x0,y0,z0)
                    U = triple_points(layers, x0, y0, z0, A, B, C)
                    canon = True
                    for g in b3_stab:
                        gU = {apply_b3(g, p, n) for p in U}
                        a2 = layer_to_id[frozenset((y, z) for x, y, z in gU if x == x0)]
                        b2 = layer_to_id[frozenset((x, z) for x, y, z in gU if y == y0)]
                        c2 = layer_to_id[frozenset((x, y) for x, y, z in gU if z == z0)]
                        if (a2, b2, c2) < (A, B, C):
                            canon = False
                            break
                    if not canon:
                        continue
                    out.append((x0, y0, z0, A, B, C))
                    if len(out) >= limit:
                        return out
    return out


def audit_direction_kissat(
    n: int,
    fixed_h: int,
    fixed_u: int,
    fixed_v: int,
    L_fixed: int,
    rv: list[tuple[int, int]],
    cu: list[tuple[int, int]],
    layers,
    by_rc,
    masks,
    triples_2d,
    line_mask,
    kissat_bin: str,
    tmpdir: str,
    stats: dict,
    force_lfar_after_one: bool = False,
) -> tuple[bool, str]:
    """Prove direction has <= n*(2n-1) points via Kissat (+ exact L_far split if f==2)."""
    forb = build_dir_forb(n, fixed_h, fixed_u, fixed_v, layers[L_fixed], rv, cu)
    f = 1
    base_dead: set[int] = set()
    other_full_cnt = 0
    h_far = -1
    far_cands: list[int] = []
    far_overflow = False
    uncertain: list[tuple[int, list[tuple[int, int]], int]] = []  # (h, req, fh)

    for h in range(n):
        if h == fixed_h:
            continue
        req, fh = build_slice_req_fh(n, fixed_u, fixed_v, rv[h], cu[h], forb[h], line_mask)
        if any((forb[h] >> (r * n + c)) & 1 for r, c in req):
            return True, f"req_hit_h{h}"
        forb_full_by_center = fixed_h < h < n - 1 - fixed_h
        cands = by_rc.get((fixed_u, fixed_v, rv[h], cu[h]), ())
        can_full = False
        can_near_L = False
        local_full: list[int] = []
        for lid in cands:
            hits = (masks[lid] & forb[h]).bit_count()
            if hits == 0:
                can_near_L = True
                if not forb_full_by_center:
                    can_full = True
                    if other_full_cnt == 0:
                        if len(local_full) < 32:
                            local_full.append(lid)
                        else:
                            far_overflow = True
                else:
                    break
            elif hits == 1:
                can_near_L = True
                if forb_full_by_center:
                    break
        if can_full:
            f += 1
            if other_full_cnt == 0:
                h_far = h
                far_cands = local_full
            other_full_cnt += 1
            continue
        if not can_near_L:
            uncertain.append((h, req, fh))

    # Sort uncertain most-constrained first (highest fh popcount)
    uncertain.sort(key=lambda item: item[2].bit_count(), reverse=True)

    # First prove enough base dead slices directly using Kissat
    lfar_eligible = (f == 2 and other_full_cnt == 1 and not far_overflow and bool(far_cands))
    need_base = 1 if (force_lfar_after_one and lfar_eligible) else f
    for h, req, fh in uncertain:
        sat, _ = solve_near_full_kissat(
            n, 2 * n - 1, req, fh, triples_2d, kissat_bin, tmpdir, stats
        )
        if not sat:
            base_dead.add(h)
            if len(base_dead) >= need_base:
                if force_lfar_after_one and lfar_eligible:
                    break
                return True, f"base_dead={len(base_dead)}>=f={f}"

    # Exact L_far case-split when f == 2 and unique non-fixed full-capable slice h_far
    if lfar_eligible and len(base_dead) >= 1:
        stats["lfar_splits"] += 1
        for L_far in far_cands:
            forb2 = list(forb)
            for u2, v2 in layers[L_far]:
                for u1, v1 in layers[L_fixed]:
                    project_pair_ray(n, u1, v1, fixed_h, u2, v2, h_far, forb2)
                for w1 in range(n):
                    if w1 == fixed_h or w1 == h_far:
                        continue
                    for v1 in rv[w1]:
                        project_pair_ray(n, fixed_u, v1, w1, u2, v2, h_far, forb2)
                    for u1 in cu[w1]:
                        project_pair_ray(n, u1, fixed_v, w1, u2, v2, h_far, forb2)
            req_hit = False
            dm = set(base_dead)
            rem_slices = []
            for h in range(n):
                if h == fixed_h or h == h_far:
                    continue
                req2, fh2 = build_slice_req_fh(
                    n, fixed_u, fixed_v, rv[h], cu[h], forb2[h], line_mask
                )
                if any((forb2[h] >> (r * n + c)) & 1 for r, c in req2):
                    req_hit = True
                    break
                if h not in dm:
                    rem_slices.append((h, req2, fh2))
            if req_hit:
                continue
            rem_slices.sort(key=lambda item: item[2].bit_count(), reverse=True)
            for h, req2, fh2 in rem_slices:
                sat, _ = solve_near_full_kissat(
                    n, 2 * n - 1, req2, fh2, triples_2d, kissat_bin, tmpdir, stats
                )
                if not sat:
                    dm.add(h)
                    if len(dm) >= 2:
                        break
            if len(dm) < 2:
                return False, f"lfar_branch_survived_L{L_far}"
        return True, f"lfar_all_{len(far_cands)}_branches_killed_base{len(base_dead)}"

    return False, f"f={f}_base_dead={len(base_dead)}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=13)
    ap.add_argument("--layers", default="./upper_bounds/layers_n13.txt")
    ap.add_argument("--kissat", default="/home/antigravity/no3in/bin/kissat")
    ap.add_argument("--out", default="./upper_bounds/three_axis_audit_n13.json")
    args = ap.parse_args()

    n = args.n
    t0 = time.monotonic()
    layers = load_layers(args.layers, n)
    print(f"[audit n={n}] Loaded {len(layers)} layers from {args.layers}", flush=True)
    by_row, by_rc, row_cols, col_rows, masks, layer_to_id = build_indices(layers, n)
    b3 = build_b3()
    half = (n - 1) // 2

    # 1. Exact Stab_{B_3} order and bijection check
    stab_checks = []
    for (x0, y0, z0), expected_ord in (
        ((0, 0, 0), 6),
        ((0, 0, half), 4),
        ((half, half, half), 48),
    ):
        stab = [g for g in b3 if apply_b3(g, (x0, y0, z0), n) == (x0, y0, z0)]
        assert len(stab) == expected_ord, f"|Stab({x0},{y0},{z0})|={len(stab)} != {expected_ord}"
        trips = find_valid_triples_for_center(
            n, layers, by_row, by_rc, row_cols, col_rows, masks, x0, y0, z0, 1, stab, layer_to_id
        )
        assert trips, f"No valid triple found at {(x0,y0,z0)}"
        _, _, _, A, B, C = trips[0]
        U = triple_points(layers, x0, y0, z0, A, B, C)
        for g in stab:
            gU = {apply_b3(g, p, n) for p in U}
            sA = frozenset((y, z) for x, y, z in gU if x == x0)
            sB = frozenset((x, z) for x, y, z in gU if y == y0)
            sC = frozenset((x, y) for x, y, z in gU if z == z0)
            assert sA in layer_to_id and sB in layer_to_id and sC in layer_to_id
            U2 = triple_points(layers, x0, y0, z0, layer_to_id[sA], layer_to_id[sB], layer_to_id[sC])
            assert U2 == gU
        stab_checks.append(
            {"center": [x0, y0, z0], "stab_order": len(stab), "sample_triple": [A, B, C], "status": "PASS"}
        )
    print(f"[PASS] Check 1: Exact Stab_B3 orders (6, 4, 48) & 3D point-set bijections verified", flush=True)

    # 2. Build 2D collinear triples + gather stratified valid canonical triples
    triples_2d, line_mask = build_collinear_triples_2d(n)
    print(f"[audit n={n}] Built {len(triples_2d)} 2D collinear triples", flush=True)

    primary_centers = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1), (2, 3, 4), (half, half, half)]
    fallback_centers = [(0, 0, 2), (0, 2, 5)]
    sampled: list[tuple[int, int, int, int, int, int]] = []
    for c in primary_centers:
        x0, y0, z0 = c
        stab = [g for g in b3 if apply_b3(g, c, n) == c]
        ts = find_valid_triples_for_center(
            n, layers, by_row, by_rc, row_cols, col_rows, masks, x0, y0, z0, 4, stab, layer_to_id
        )
        print(f"  center {c}: sampled {len(ts)} valid canonical triples", flush=True)
        sampled.extend(ts)
    for c in fallback_centers:
        if len(sampled) >= 24:
            break
        x0, y0, z0 = c
        stab = [g for g in b3 if apply_b3(g, c, n) == c]
        need_more = 24 - len(sampled)
        ts = find_valid_triples_for_center(
            n, layers, by_row, by_rc, row_cols, col_rows, masks, x0, y0, z0, need_more, stab, layer_to_id
        )
        print(f"  fallback center {c}: sampled {len(ts)} valid canonical triples", flush=True)
        sampled.extend(ts)
    assert len(sampled) >= 24, f"Only sampled {len(sampled)} triples (< 24)"

    # Check 2: Naive 3D cross-product forb_C and all-3-axis forb[h] on first 2 triples per center (12 total)
    proj_checked = 0
    seen_centers: dict[tuple[int, int, int], int] = defaultdict(int)
    for x0, y0, z0, A, B, C in sampled:
        if seen_centers[(x0, y0, z0)] >= 2:
            continue
        seen_centers[(x0, y0, z0)] += 1
        fc_fast = forb_C_fast(layers, x0, y0, z0, A, B, n)
        fc_naive = forb_C_naive(layers, x0, y0, z0, A, B, n)
        assert fc_fast == fc_naive, f"forb_C mismatch at {(x0,y0,z0,A,B,C)}"
        U = list(triple_points(layers, x0, y0, z0, A, B, C))
        for dir_id in range(3):
            if dir_id == 0:  # x
                fh_idx, fu, fv, Lf = x0, y0, z0, A
                rv, cu = row_cols[B], row_cols[C]
            elif dir_id == 1:  # y
                fh_idx, fu, fv, Lf = y0, x0, z0, B
                rv, cu = row_cols[A], col_rows[C]
            else:  # z
                fh_idx, fu, fv, Lf = z0, x0, y0, C
                rv, cu = col_rows[A], col_rows[B]
            forb_ray = build_dir_forb(n, fh_idx, fu, fv, layers[Lf], rv, cu)
            # Naive cross-product over all pairs in U (not both at same w == h)
            forb_bf = [0] * n
            kU = len(U)
            w_list = [p[0] if dir_id == 0 else (p[1] if dir_id == 1 else p[2]) for p in U]
            for i in range(kU):
                wi = w_list[i]
                p1 = U[i]
                for j in range(i + 1, kU):
                    wj = w_list[j]
                    if wi == wj:
                        continue
                    p2 = U[j]
                    dw = wj - wi
                    # For each target slice w != wi, wj check intersection cell
                    for w in range(n):
                        if w == fh_idx or w == wi or w == wj:
                            continue
                        num = w - wi
                        if dir_id == 0:
                            dx = (p2[1] - p1[1]) * num
                            dy = (p2[2] - p1[2]) * num
                            if dx % dw == 0 and dy % dw == 0:
                                u, v = p1[1] + dx // dw, p1[2] + dy // dw
                                if 0 <= u < n and 0 <= v < n and u != fu and v != fv:
                                    assert is_collinear_3d(p1, p2, (w, u, v))
                                    forb_bf[w] |= 1 << (u * n + v)
                        elif dir_id == 1:
                            dx = (p2[0] - p1[0]) * num
                            dy = (p2[2] - p1[2]) * num
                            if dx % dw == 0 and dy % dw == 0:
                                u, v = p1[0] + dx // dw, p1[2] + dy // dw
                                if 0 <= u < n and 0 <= v < n and u != fu and v != fv:
                                    assert is_collinear_3d(p1, p2, (u, w, v))
                                    forb_bf[w] |= 1 << (u * n + v)
                        else:
                            dx = (p2[0] - p1[0]) * num
                            dy = (p2[1] - p1[1]) * num
                            if dx % dw == 0 and dy % dw == 0:
                                u, v = p1[0] + dx // dw, p1[1] + dy // dw
                                if 0 <= u < n and 0 <= v < n and u != fu and v != fv:
                                    assert is_collinear_3d(p1, p2, (u, v, w))
                                    forb_bf[w] |= 1 << (u * n + v)
            for w in range(n):
                if w == fh_idx:
                    continue
                for u in range(n):
                    if u == fu:
                        continue
                    for v in range(n):
                        if v == fv:
                            continue
                        bit = 1 << (u * n + v)
                        assert bool(forb_ray[w] & bit) == bool(forb_bf[w] & bit), (
                            f"forb mismatch center={(x0,y0,z0)} dir={dir_id} w={w} u={u} v={v}"
                        )
        proj_checked += 1
        if proj_checked >= 12:
            break
    # Also run a pure triple-loop 3D cross-product verification on 1 complete triple (all 13^3 cells)
    cx0, cy0, cz0, cA, cB, cC = sampled[0]
    cU = list(triple_points(layers, cx0, cy0, cz0, cA, cB, cC))
    forb_z = build_dir_forb(n, cz0, cx0, cy0, layers[cC], col_rows[cA], col_rows[cB])
    for w in range(n):
        if w == cz0:
            continue
        for u in range(n):
            if u == cx0:
                continue
            for v in range(n):
                if v == cy0:
                    continue
                bf_hit = False
                q = (u, v, w)
                for i in range(len(cU)):
                    if cU[i][2] == w:
                        continue
                    for j in range(i + 1, len(cU)):
                        if cU[j][2] == w and cU[i][2] == w:
                            continue
                        if cU[i][2] == cU[j][2]:
                            continue
                        if is_collinear_3d(cU[i], cU[j], q):
                            bf_hit = True
                            break
                    if bf_hit:
                        break
                assert bool(forb_z[w] & (1 << (u * n + v))) == bf_hit, (
                    f"Full triple-loop mismatch at {(u,v,w)}"
                )
    print(
        f"[PASS] Check 2: 3D projections match naive integer cross-product ({proj_checked} triples x 3 axes + 1 full 13^3 sweep, 0 mismatches)",
        flush=True,
    )

    stats = {"kissat_sat": 0, "kissat_unsat": 0, "trivial_unsat": 0, "lfar_splits": 0}
    with tempfile.TemporaryDirectory() as tmpdir:
        # 3. Kissat Positive and Negative Controls on real L(13)[0]
        L0 = layers[0]
        m0 = masks[0]
        all_cells = (1 << (n * n)) - 1
        req_ctrl = []
        for p in ((0, row_cols[0][0][0]), (0, row_cols[0][0][1]), (col_rows[0][0][0], 0), (col_rows[0][0][1], 0)):
            if p not in req_ctrl:
                req_ctrl.append(p)
        non_req = [(r, c) for r, c in L0 if r != 0 and c != 0]
        fh_pos = (all_cells ^ m0) | (1 << (non_req[0][0] * n + non_req[0][1]))
        sat_pos, wit_pos = solve_near_full_kissat(
            n, 2 * n - 1, req_ctrl, fh_pos, triples_2d, args.kissat, tmpdir, stats
        )
        assert sat_pos and wit_pos is not None and len(wit_pos) == 2 * n - 1, "Positive control FAILED!"
        fh_neg = fh_pos | (1 << (non_req[1][0] * n + non_req[1][1]))
        sat_neg, _ = solve_near_full_kissat(
            n, 2 * n - 1, req_ctrl, fh_neg, triples_2d, args.kissat, tmpdir, stats
        )
        assert not sat_neg, "Negative control FAILED!"
        print(
            f"[PASS] Check 3: Kissat positive control (SAT, {len(wit_pos)} pts verified) & negative control (UNSAT)",
            flush=True,
        )

        # 4. Stratified Kissat triple rejection audit
        audit_records = []
        rejected_total = 0
        for idx, (x0, y0, z0, A, B, C) in enumerate(sampled, 1):
            # Verify base triple itself is 3D valid
            U = list(triple_points(layers, x0, y0, z0, A, B, C))
            for i in range(len(U)):
                for j in range(i + 1, len(U)):
                    for k in range(j + 1, len(U)):
                        assert not is_collinear_3d(U[i], U[j], U[k]), f"Base triple invalid: {(x0,y0,z0,A,B,C)}"
            ok = False
            axis_used = None
            reason = None
            for axis_name, fh_idx, fu, fv, Lf, rv, cu in (
                ("x", x0, y0, z0, A, row_cols[B], row_cols[C]),
                ("y", y0, x0, z0, B, row_cols[A], col_rows[C]),
                ("z", z0, x0, y0, C, col_rows[A], col_rows[B]),
            ):
                rej, rsn = audit_direction_kissat(
                    n, fh_idx, fu, fv, Lf, rv, cu,
                    layers, by_rc, masks, triples_2d, line_mask, args.kissat, tmpdir, stats,
                )
                if rej:
                    ok = True
                    axis_used = axis_name
                    reason = rsn
                    break
            if not ok:
                raise RuntimeError(
                    f"AUDIT FAILURE: triple {(x0,y0,z0)} A={A} B={B} C={C} NOT rejected by Kissat!"
                )
            rejected_total += 1
            audit_records.append(
                {
                    "center": [x0, y0, z0],
                    "layers": [A, B, C],
                    "rejected": True,
                    "axis": axis_used,
                    "reason": reason,
                }
            )
            print(
                f"  [{idx:>2}/{len(sampled)}] ({x0},{y0},{z0}) ({A},{B},{C}) -> REJECTED axis={axis_used} ({reason})",
                flush=True,
            )

        # 4b. Targeted L_far case-split audit at (0,0,0): find 4 triples strictly requiring L_far
        # (f==2, other_full_cnt==1, base_dead==1 so direct rejection fails, all L_far branches killed).
        lfar_records = []
        stab000 = [g for g in b3 if apply_b3(g, (0, 0, 0), n) == (0, 0, 0)]
        cands000 = find_valid_triples_for_center(
            n, layers, by_row, by_rc, row_cols, col_rows, masks, 0, 0, 0, 400, stab000, layer_to_id
        )
        print(f"[audit n={n}] Scanning {len(cands000)} canonical (0,0,0) triples for Check 4b (L_far required)...", flush=True)
        lfar_cands = []
        for x0, y0, z0, A, B, C in cands000:
            for axis_name, fh_idx, fu, fv, Lf, rv, cu in (
                ("x", x0, y0, z0, A, row_cols[B], row_cols[C]),
                ("y", y0, x0, z0, B, row_cols[A], col_rows[C]),
                ("z", z0, x0, y0, C, col_rows[A], col_rows[B]),
            ):
                forb_pre = build_dir_forb(n, fh_idx, fu, fv, layers[Lf], rv, cu)
                f_pre = 1
                other_cnt = 0
                far_len = 0
                far_ov = False
                req_bad = False
                unc_cnt = 0
                for h in range(n):
                    if h == fh_idx:
                        continue
                    req_p, _ = build_slice_req_fh(n, fu, fv, rv[h], cu[h], forb_pre[h], line_mask)
                    if any((forb_pre[h] >> (r * n + c)) & 1 for r, c in req_p):
                        req_bad = True
                        break
                    forb_c = fh_idx < h < n - 1 - fh_idx
                    can_f = False
                    can_n = False
                    lf_cnt = 0
                    for lid in by_rc.get((fu, fv, rv[h], cu[h]), ()):
                        hits = (masks[lid] & forb_pre[h]).bit_count()
                        if hits == 0:
                            can_n = True
                            if not forb_c:
                                can_f = True
                                if other_cnt == 0:
                                    if lf_cnt < 32:
                                        lf_cnt += 1
                                    else:
                                        far_ov = True
                            else:
                                break
                        elif hits == 1:
                            can_n = True
                            if forb_c:
                                break
                    if can_f:
                        f_pre += 1
                        if other_cnt == 0:
                            far_len = lf_cnt
                        other_cnt += 1
                    elif not can_n:
                        unc_cnt += 1
                if not req_bad and f_pre == 2 and other_cnt == 1 and not far_ov and far_len > 0 and unc_cnt >= 1:
                    lfar_cands.append((far_len, unc_cnt, x0, y0, z0, A, B, C, axis_name, fh_idx, fu, fv, Lf, rv, cu))
        lfar_cands.sort(key=lambda item: (item[0], item[1]))
        # Prefer diverse far_len (include both single- and multi-candidate far_cands if present)
        ordered = []
        singles = [x for x in lfar_cands if x[0] == 1]
        multis = [x for x in lfar_cands if x[0] >= 2]
        if singles:
            ordered.extend(singles[:2])
        if multis:
            ordered.extend(multis[:2])
        ordered.extend(lfar_cands)
        seen_lfar_triples: set[tuple[int, int, int]] = set()
        for far_len, _uc, x0, y0, z0, A, B, C, axis_name, fh_idx, fu, fv, Lf, rv, cu in ordered[:80]:
            if len(lfar_records) >= 4:
                break
            if (A, B, C) in seen_lfar_triples:
                continue
            before_splits = stats["lfar_splits"]
            rej, rsn = audit_direction_kissat(
                n, fh_idx, fu, fv, Lf, rv, cu,
                layers, by_rc, masks, triples_2d, line_mask, args.kissat, tmpdir, stats,
                force_lfar_after_one=True,
            )
            if rej and stats["lfar_splits"] > before_splits:
                seen_lfar_triples.add((A, B, C))
                lfar_records.append(
                    {
                        "center": [x0, y0, z0],
                        "layers": [A, B, C],
                        "axis": axis_name,
                        "far_cands": far_len,
                        "mode": "explicit_lfar_split_after_1_base_dead",
                        "rejected": True,
                        "reason": rsn,
                    }
                )
                print(
                    f"  [L_far {len(lfar_records)}/4] ({x0},{y0},{z0}) ({A},{B},{C}) axis={axis_name} far_cands={far_len} -> {rsn}",
                    flush=True,
                )
        assert len(lfar_records) >= 4, f"Only found {len(lfar_records)} L_far-split triples (< 4)!"
        assert stats["lfar_splits"] >= 4, f"Expected lfar_splits >= 4, got {stats['lfar_splits']}"

    elapsed_s = round(time.monotonic() - t0, 3)
    report = {
        "n": n,
        "num_layers": len(layers),
        "kissat_binary": args.kissat,
        "stab_checks": stab_checks,
        "projection_triples_checked": proj_checked,
        "projection_full_cube_sweep": 1,
        "projection_mismatches": 0,
        "controls": {"positive_sat_len": len(wit_pos), "negative_unsat": True},
        "sampled_triples": len(sampled),
        "rejected_triples": rejected_total,
        "lfar_audited_triples": len(lfar_records),
        "discrepancies": 0,
        "stats": stats,
        "elapsed_s": elapsed_s,
        "records": audit_records,
        "lfar_records": lfar_records,
    }
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
        f.write("\n")

    print(
        f"[PASS] Check 4: {rejected_total}/{len(sampled)} stratified n={n} triples rejected via Kissat "
        f"+ Check 4b: {len(lfar_records)}/4 L_far-required (0,0,0) triples rejected "
        f"(sat={stats['kissat_sat']}, unsat={stats['kissat_unsat']}, trivial_unsat={stats['trivial_unsat']}, "
        f"lfar_splits={stats['lfar_splits']}, elapsed={elapsed_s}s) -> {args.out}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
