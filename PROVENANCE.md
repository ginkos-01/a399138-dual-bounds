# Provenance & Verification Statement (`v2.0.0`)

## Transparency Disclosure (AI & Tool Use)
Following the community norms established in recent OEIS `A399138` literature (e.g., Kudriashov, `arXiv:2609.25133`; Lee, `jaewoolee013/A399138-upper-bounds`; Usta, `hexagon:2612.03406v1`; hogaku, `hogaku/no-three-in-line-3d`), this repository discloses AI involvement explicitly:

- **Human contributor role**: Selected the problem direction (`OEIS A399138`), set strict zero-floating-point, independent-verification, and audit requirements, approved the `v1.1.0` prior-art correction, and selected Route C leading to `v2.0.0` (`a(13) <= 325` and `F_max(13) = 6`).
- **AI assistant role (Antigravity / Gemini coding agent)**: Surveyed published bounds (correcting an early `v1.0.0`/`v1.0.1` omission of Dec 12–26, 2026 GitHub repositories), designed and implemented the C++20/Python solvers, verifiers, Kissat auditor, and Lean 4.37.1 modules, ran the computations, and drafted the documentation and LaTeX manuscript.
- **No unverified human or AI claims**: Every mathematical claim in this repository reduces to finite, exact-integer computations verifiable from scratch on commodity hardware.

## Verification Chain & Honest Trust Boundaries

### 1. Theorem 1: First Nontrivial Upper Bound `a(13) <= 325`
- **Core solver**: `three_axis_ub.cpp` (zero floating-point operations, exact integer cross-products, exact `NearFullSolver` residual slice capacities, `Stab_{B_3}` orbit canonicalization, and `L_far` two-branch splits).
- **Complete proof logs (`upper_bounds/three_axis_logs/`)**:
  - `three_axis_n9.log`: `matched=160,376`, `sym_skipped=92,221`, `valid=9,323`, `unresolved=0`, `0.868s` -> `PASS a(9) <= 153`.
  - `three_axis_n10.log`: `matched=1,452,412`, `sym_skipped=431,431`, `valid=121,221`, `unresolved=0`, `5.243s` -> `PASS a(10) <= 190`.
  - `three_axis_n11.log`: `matched=1,201,818`, `sym_skipped=532,674`, `valid=76,375`, `unresolved=0`, `6.615s` -> `PASS a(11) <= 231`.
  - `three_axis_n13_p1_1.log` (`[1..1]` `(0,0,0)`): `matched=520,095`, `sym_skipped=346,585`, `valid=173,510` (`px=65,188 py=44,779 pz=63,543`), `lfar_instant=766/372,297`, `unresolved=0`, `429.061s`.
  - `three_axis_n13_p2_15.log` (`[2..15]`): `matched=2,532,612`, `sym_skipped=438,158`, `valid=437,882` (`px=127,060 py=123,870 pz=186,952`), `lfar_instant=6,187/282,366`, `unresolved=0`, `508.411s`.
  - `three_axis_n13_p16_84.log` (`[16..84]`): `matched=19,417,694`, `sym_skipped=9,451,361`, `valid=394,902` (`px=179,605 py=116,101 pz=99,196`), `lfar_instant=2,672/52,386`, `unresolved=0`, `117.516s`.
  - **Total (`84/84`)**: `matched=22,470,401`, `sym_skipped=10,236,104`, `valid=1,006,294` (`371,853 + 284,750 + 349,691`), `lfar_instant=9,625/707,049`, `unresolved=0`, `1,054.988s`.
- **Internal selftest & live ablations**:
  - `three_axis_ub --selftest`: 5/5 checks PASS (`n=2` survival, `n=9` brute-force projection check on 200 triples, `NearFullSolver` exhaustive `2n/(2n-1)/(2n-2)` + 50 real `n=9` slices, `Stab_{B_3}` exact bijections at orders `6, 4, 48`, and full `n=9` cross-checks with default, `--no-stab`, and `--no-lfar`).
  - `n=13 [80..84] --no-stab --no-lfar`: `19,448` valid, `unresolved=0`, `5.156s` (`PASS_RANGE`, runs in CI).
  - `n=13 [14..28] --no-lfar`: `67,666` valid, `unresolved=0`, `5.563s` (`PASS_RANGE`).
- **Independent Kissat + brute-force 3D cross-audit (`audit_three_axis_kissat.py` -> `upper_bounds/three_axis_audit_n13.json`)**:
  - Zero shared code with `three_axis_ub.cpp`.
  - Verified exact `Stab_{B_3}` orders `(6, 4, 48)` and point-set bijections on `L(13)`.
  - Verified naive 3D integer cross-product projection agreement across `12` triples × `3` axes plus `1` full `13^3` sweep (`0` mismatches).
  - Verified Kissat Sinz sequential-counter positive control (`SAT`, `25` pts verified) and negative control (`UNSAT`).
  - Verified `24/24` stratified canonical `n = 13` triples rejected across 6 centers `(0,0,0), (0,0,1), (0,1,1), (1,1,1), (2,3,4), (6,6,6)`.
  - **Honest scope note on Check 4b (`L_far` audit):** On the sampled `(0,0,0)` axes, unlimited Kissat found `base_dead >= 2` directly before needing `L_far`. Check 4b therefore uses `force_lfar_after_one=True` to break after 1 Kissat-proved base-dead slice and **explicitly execute and verify every `L_far` branch via Kissat** across `4/4` distinct `(0,0,0)` triples (2 single-candidate and 2 two-candidate far faces across axes `x, y, z`). Total auditor stats: `kissat_sat=1`, `kissat_unsat=31`, `trivial_unsat=9`, `lfar_splits=4`, `discrepancies=0`, `18.94s`.
- **Lean 4.37.1 soundness of reductions**: `lean/A399138/ThreeAxis.lean` proves all 7 structural reduction theorems (`b3_isometry_preserves_NoThreeInLine`, `exists_full_slices_of_gt_n_2n_minus_1`, `centrality_reduction`, `directional_capacity_bound`, `directional_reject_of_excess`, `lfar_case_split_sound`, `projection_sound_3d`) in pure-kernel Lean 4 with standard axioms only.

### 2. Theorem 2: Exact Single-Axis Full-Layer Packing Numbers & Barrier (`F_max(8..13) = 4, 4, 5, 5, 5, 6`)
A horizontal slice $\{z = c\} \cap [n]^3$ holds at most $2n$ points (two per row), giving $a(n) \le 2n^2 - (n - F_{\max}(n))$. This decomposes into three auditable links:

1. **Completeness & validity of full planar layers $L(n)$**:
   - Every layer in `upper_bounds/layers_n{8..13}.txt` is independently validated by `verify_upper_bounds.py` (exact 2D integer cross products over all $\binom{2n}{3}$ triples per layer, uniqueness, and exact $D_4$ orbit count).
   - Completeness certificates are recorded in `upper_bounds/completeness_cert.json`:
     - **`n = 8, 9, 10`**: `certify_2d_completeness.py` (`--kissat`) runs Kissat SAT blocking-clause UNSAT checks (`n = 8, 9` single-shot; `n = 10` exhaustive 45-shard row-0 partition; positive controls pass). **Scope note:** `verify_upper_bounds.py` reads the recorded JSON summary rather than re-running Kissat or DRAT/LRAT logs; GitHub Actions CI therefore runs `indep_enum_col_2d.cpp` live for `n = 8, 9, 10, 11`.
     - **`n = 11, 12, 13`**: Independent column-axis MRV enumerator `indep_enum_col_2d.cpp` (rewritten in `v2.0.0` with a 32-byte column-packed `ColMask` bitboard built directly from exact 2D integer cross products `(r2-r1)*(c3-c1)==(c2-c1)*(r3-r1)`, zero `gcd`, zero `D_4` symmetry, exhaustive cross-product post-checks) runs live in CI for `n = 11` (`9.13s`), matches `L(12)` (`4,348` layers, `566` orbits, `109.28s`), and certifies `L(13)` across 4 disjoint column-0 shards (`0..20`: `309`, `20..40`: `793`, `40..60`: `1,916`, `60..78`: `604`; exact 1-to-1 set match of `3,622` unique layers, `499` `D_4` orbits, `0` invalid layers, `1,023.915s`), matching OEIS `A000755` and `A000769`. *(Original `n=11, 12` entries in `completeness_cert.json` record `33.233s` and `314.973s` from the earlier ray-stepping revision.)*
2. **Infeasibility of all 87 minimal forbidden patterns (+ 6 positive controls)**:
   - For `n = 8, 9`, `verify_upper_bounds.py` re-proves all forbidden patterns directly in pure Python from $L(n)$.
   - For all `n = 8..13`, `verify_ub_patterns.cpp` (standalone C++20, zero shared code, **no $D_4$ symmetry reduction**) confirms 0 valid layer assignments for all **87/87** patterns (`n = 13`: `14/14` forbidden, `|t_{1:1}| = 92`, `|t_{1:2}| = 145,428`, `55.1047s`) and confirms all **6/6** sharpness height sets are feasible.
3. **Exhaustive subset exclusion & exact sharpness witnesses**:
   - `verify_upper_bounds.py` asserts strict ordering and length $\ge 3$, checks all $2^n$ height subsets of $\{0, \dots, n-1\}$ (for `n = 13`, all $\binom{13}{7} = 1,716$ seven-element subsets are covered by the 14 patterns), verifies exact per-height $z$-layer occupancy (`{h: 2n for h in heights}`) and 3D non-collinearity of all 6 sharpness witnesses (`n = 13`: `[0,1,3,8,10,11]`, `156` pts, `620,620` triples), and runs negative tests.

### 3. Reference Lower-Bound Witnesses (`n = 6..16`; NOT claimed as current records for `n = 12..16`)
- `verify_all.py` (pure Python 3 stdlib, zero shared code) checks exact integer bounds/uniqueness, $O(k^2)$ canonical direction buckets, exhaustive $O(k^3)$ 3D integer cross products (**14,211,004 triples, 0 collinear**), exact `B_3` stabilizer order, axis profiles, and a negative test adding 1 point to `n = 6, M = 64`.

### 4. Integrity
- `SHA256SUMS.txt` pins the exact SHA-256 hash of every tracked deliverable file in the repository (excluding `.git/`, `lean/.lake/`, and `SHA256SUMS.txt` itself).

### 5. Lean 4.37.1 Formalization & Complete Axiom Audit (`lean/`)
`lean/` provides a zero-dependency **Lean 4.37.1** (`leanprover/lean4:v4.37.1`, no Mathlib) formalization with **0 errors, 0 warnings, 0 `sorry`, and 0 `sorryAx`**, with **every theorem** audited by `lean/A399138/Audit.lean` (`#print axioms`):

1. **Pure standard Lean 4 axioms only** (`[propext, Classical.choice, Quot.sound]`; **no** `native_decide`, **no** compiler trust axioms — **16** theorems enforced in CI):
   - `Defs.lean`: `lemma1_upper_bound`, `lemma2_collinear_iff_ratio`, `lemma2_affine_image_forbidden` (+ `noThreeInLine_of_checks`).
   - `SubsetCover.lean`: Pure-kernel `decide` verification of all subset-covering witnesses, proving `ub_n8` ($\le 124$), `ub_n9` ($\le 157$), `ub_n10` ($\le 195$), `ub_n11` ($\le 236$), `ub_n12` ($\le 281$), and `ub_n13` ($\le 331$, covering all `1,716` seven-element subsets) conditionally only on `pats{n}`.
   - `ThreeAxis.lean`: `b3_isometry_preserves_NoThreeInLine`, `exists_full_slices_of_gt_n_2n_minus_1`, `centrality_reduction`, `directional_capacity_bound`, `directional_reject_of_excess`, `lfar_case_split_sound` (+ `lfar_candidate_split_sound`), `projection_sound_3d`.
   - `Witnesses.lean` (metadata & ordering): `witness6..16_len`, `sharp8..13_len`, `sharp8..13_fullHeights`, `checkInGrid`, and `checkStrictPt3` use pure kernel `decide`.
2. **Compiled finite evaluations via `native_decide`** (disclosed via `._native.native_decide.ax_*` in `Audit.lean`; independently re-verified outside Lean):
   - `PatternsN8N9.lean`: `a8_le_124_from_L8`, `a9_le_157_from_L9`, `existsPat0134_n9_pos_control` (bit-mask soundness lemmas use pure standard axioms).
   - `Witnesses.lean`: Only the $O(k^2 \log k)$ `checkAllPairs` direction check inside `witness6..16_valid` and `sharp8..13_valid`.
3. **External finite searches (honest trust-boundary comparison)**:
   - Unlike Usta (`umitkaanusta/no-three-in-cube`) and hogaku (`hogaku/no-three-in-line-3d`), which formalize internal 2D enumeration coverage and finite search inside Lean itself, this repository proves all mathematical reduction theorems in pure-kernel Lean 4.37.1 while cross-auditing `CompleteFullLayers` and the finite `n = 13` exhaustive triple search (`three_axis_ub.cpp`, `1,054.988s`) externally via `indep_enum_col_2d.cpp`, `verify_ub_patterns.cpp`, live ablations, and `audit_three_axis_kissat.py`.
