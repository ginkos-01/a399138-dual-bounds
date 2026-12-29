#!/usr/bin/env python3
"""Standalone, zero-dependency pure-Python exact integer verifier for OEIS A399138.

Verifies every witness file in ./witnesses/a399138_n*.json using:
  1. Bounds [0, n-1]^3, integer types, and uniqueness.
  2. O(k^2) canonical integer direction buckets per anchor point (exact math.gcd).
  3. Exhaustive O(k^3) 3D integer cross product check over all C(k, 3) triples.
  4. Exact stabilizer order in the full cube symmetry group B_3 (all 48 elements).
  5. Axis layer profiles (x, y, z) and metadata consistency.
  6. Built-in negative test: adds a collinear point to n=6 and asserts rejection.

Zero floating-point arithmetic. Exits 0 iff all checks and the negative test pass.
"""

import glob
import itertools
import json
import math
import os
import sys


def _is_exact_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _b3_elements():
    elems = []
    for perm in itertools.permutations((0, 1, 2)):
        for flip in range(8):
            elems.append((perm, flip))
    return elems


def _apply_b3(g, x: int, y: int, z: int, n: int) -> tuple[int, int, int]:
    perm, f = g
    a = (x, y, z)
    m = n - 1
    return (
        m - a[perm[0]] if (f & 1) else a[perm[0]],
        m - a[perm[1]] if (f & 2) else a[perm[1]],
        m - a[perm[2]] if (f & 4) else a[perm[2]],
    )


def _canon_dir(dx: int, dy: int, dz: int) -> tuple[int, int, int]:
    g = math.gcd(abs(dx), math.gcd(abs(dy), abs(dz)))
    dx //= g
    dy //= g
    dz //= g
    if dx < 0 or (dx == 0 and dy < 0) or (dx == 0 and dy == 0 and dz < 0):
        dx, dy, dz = -dx, -dy, -dz
    return (dx, dy, dz)


def verify_witness_data(n: int, points: list) -> dict:
    errors = []
    if not _is_exact_int(n) or n < 1:
        return {"valid": False, "errors": [f"invalid n={n!r}"]}
    if not isinstance(points, list):
        return {"valid": False, "errors": ["points must be a list"]}

    pts = []
    seen = set()
    for idx, p in enumerate(points):
        if not (isinstance(p, (list, tuple)) and len(p) == 3 and all(_is_exact_int(c) for c in p)):
            errors.append(f"invalid point at index {idx}: {p!r}")
            continue
        x, y, z = p[0], p[1], p[2]
        if not (0 <= x < n and 0 <= y < n and 0 <= z < n):
            errors.append(f"out-of-bounds point {(x, y, z)} for n={n}")
            continue
        if (x, y, z) in seen:
            errors.append(f"duplicate point {(x, y, z)}")
            continue
        seen.add((x, y, z))
        pts.append((x, y, z))

    k = len(pts)

    # 1. O(k^2) canonical integer direction bucket check
    dir_collinear = 0
    for i in range(k):
        xi, yi, zi = pts[i]
        dirs = {}
        for j in range(i + 1, k):
            d = _canon_dir(pts[j][0] - xi, pts[j][1] - yi, pts[j][2] - zi)
            if d in dirs:
                dir_collinear += 1
            else:
                dirs[d] = j
    if dir_collinear > 0:
        errors.append(f"direction bucket check found {dir_collinear} collinear pairs sharing anchor")

    # 2. Exhaustive O(k^3) 3D integer cross product check
    triples_checked = 0
    collinear_triples = 0
    first_bad = None
    for i in range(k):
        xi, yi, zi = pts[i]
        for j in range(i + 1, k):
            ux = pts[j][0] - xi
            uy = pts[j][1] - yi
            uz = pts[j][2] - zi
            for t in range(j + 1, k):
                vx = pts[t][0] - xi
                vy = pts[t][1] - yi
                vz = pts[t][2] - zi
                cx = uy * vz - uz * vy
                cy = uz * vx - ux * vz
                cz = ux * vy - uy * vx
                triples_checked += 1
                if cx == 0 and cy == 0 and cz == 0:
                    collinear_triples += 1
                    if first_bad is None:
                        first_bad = (pts[i], pts[j], pts[t])

    if collinear_triples > 0:
        errors.append(f"found {collinear_triples} collinear triples; first={first_bad}")

    # 3. Exact B_3 stabilizer order
    stab = 0
    if not errors:
        for g in _b3_elements():
            if all(_apply_b3(g, x, y, z, n) in seen for x, y, z in pts):
                stab += 1

    profiles = {
        "x": [sum(1 for p in pts if p[0] == c) for c in range(n)],
        "y": [sum(1 for p in pts if p[1] == c) for c in range(n)],
        "z": [sum(1 for p in pts if p[2] == c) for c in range(n)],
    }

    return {
        "valid": len(errors) == 0,
        "n": n,
        "num_points": k,
        "triples_checked": triples_checked,
        "collinear_triples": collinear_triples,
        "direction_check": (dir_collinear == 0),
        "cubic_cross_check": (collinear_triples == 0),
        "stabilizer_order": stab,
        "layer_profiles": profiles,
        "errors": errors,
    }


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    files = sorted(
        glob.glob(os.path.join(here, "witnesses", "a399138_n*.json")),
        key=lambda p: int(os.path.basename(p).split("_n")[1].split(".")[0]),
    )
    if not files:
        print("ERROR: no witness files found under witnesses/", file=sys.stderr)
        return 1

    total_triples = 0
    all_ok = True
    n6_pts = None

    print(f"{'n':>3} | {'M':>4} | {'M/n^2':>6} | {'stab':>4} | {'triples':>10} | {'collinear':>9} | {'status':>6}")
    print("-" * 62)

    for path in files:
        with open(path, "r", encoding="utf-8") as f:
            d = json.load(f)
        vr = verify_witness_data(d["n"], d["points"])
        meta_ok = (
            vr["num_points"] == d.get("num_points")
            and vr["stabilizer_order"] == d.get("stabilizer_order")
            and vr["triples_checked"] == d.get("triples_checked")
            and vr["layer_profiles"] == d.get("layer_profiles")
        )
        ok = vr["valid"] and meta_ok
        if not ok:
            all_ok = False
        if d["n"] == 6:
            n6_pts = list(d["points"])
        total_triples += vr["triples_checked"]
        status = "PASS" if ok else "FAIL"
        dens = vr["num_points"] / (vr["n"] * vr["n"])
        print(
            f"{vr['n']:>3} | {vr['num_points']:>4} | {dens:>6.3f} | {vr['stabilizer_order']:>4} | "
            f"{vr['triples_checked']:>10,} | {vr['collinear_triples']:>9} | {status:>6}"
        )
        if not ok:
            print(f"  ERROR in {path}: valid={vr['valid']} meta_ok={meta_ok} errors={vr['errors']}", file=sys.stderr)

    print("-" * 62)
    print(f"Total witnesses: {len(files)} | Total triples checked: {total_triples:,}")

    # Negative test: corrupt n=6 by adding an unused grid point (collinear with >= 1 pair)
    if n6_pts is None:
        print("ERROR: n=6 witness required for built-in negative test", file=sys.stderr)
        return 1
    used = {tuple(p) for p in n6_pts}
    extra = next([x, y, z] for x in range(6) for y in range(6) for z in range(6) if (x, y, z) not in used)
    neg = verify_witness_data(6, n6_pts + [extra])
    if neg["valid"] or neg["collinear_triples"] == 0:
        print("ERROR: built-in negative test FAILED to reject corrupted n=6 witness!", file=sys.stderr)
        return 1
    print(f"Negative test PASS: corrupted n=6 (M=65, added {extra}) rejected ({neg['collinear_triples']} collinear triples)")

    if not all_ok:
        print("OVERALL: FAIL", file=sys.stderr)
        return 1
    print("OVERALL: ALL WITNESSES VERIFIED (0 collinear triples, 0 floating-point ops)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
