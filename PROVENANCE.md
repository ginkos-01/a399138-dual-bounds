# Provenance & Verification Statement (`v1.1.0`)

## Transparency Disclosure (AI & Tool Use)
Following the community norms established in recent OEIS `A399138` literature (e.g., Kudriashov, `arXiv:2609.25133`; Lee, `jaewoolee013/A399138-upper-bounds`; Usta, `hexagon:2612.03406v1`; hogaku, `hogaku/no-three-in-line-3d`), this repository discloses AI involvement explicitly:

- **Human contributor role**: Selected the problem direction (`OEIS A399138`), set strict zero-floating-point, independent-verification, and audit requirements, and approved the `v1.1.0` correction and publication choices.
- **AI assistant role (Antigravity / Gemini coding agent)**: Surveyed published bounds (note: the `v1.0.0`/`v1.0.1` literature search missed December 12–26, 2026 GitHub repositories; `v1.1.0` corrects this completely after an adversarial audit), designed and implemented the C++20/Python search, exclusion, verification, and Lean 4 modules, ran the computations, and drafted the documentation.
- **No unverified human or AI claims**: Every mathematical claim in this repository reduces to finite, exact-integer computations verifiable from scratch on commodity hardware.

## Verification Chain & Honest Trust Boundaries

### 1. Reference Lower-Bound Witnesses (`n = 6..16`; NOT claimed as current records for `n = 12..16`)
- **Object**: Explicit sorted integer coordinate lists in `witnesses/a399138_n*.json`.
- **Independent Verifier**: `verify_all.py` (pure Python 3 standard library, zero external dependencies, shares zero code with any solver).
- **Checks performed**:
  1. Exact integer types, bounds `[0, n-1]^3`, and uniqueness.
  2. $O(k^2)$ canonical integer direction buckets per anchor point (via exact `math.gcd`).
  3. Exhaustive $O(k^3)$ 3D integer cross products $(p_2 - p_1) \times (p_3 - p_1) \neq (0, 0, 0)$ over all $\binom{M}{3}$ triples (**14,211,004 triples checked, 0 collinear**).
  4. Exact stabilizer order over all 48 cube symmetries $B_3$ and axis layer-profile consistency.
  5. Built-in negative test: inserts one unused point into the certified optimum `n = 6, M = 64` and asserts rejection.

### 2. Exact Single-Axis Full-Layer Packing Numbers & Barrier (`F_max(8..12) = 4, 4, 5, 5, 5`)
A horizontal slice $\{z = c\} \cap [n]^3$ holds at most $2n$ points (two per row). If at most $F_{\max}(n)$ slices can attain the full $2n$ points simultaneously, then at least $n - F_{\max}(n)$ slices hold at most $2n - 1$ points, giving $a(n) \le 2n^2 - (n - F_{\max}(n))$. This decomposes into three auditable links:

1. **Completeness & validity of full planar layers $L(n)$**:
   - Every layer in `upper_bounds/layers_n{n}.txt` is independently validated by `verify_upper_bounds.py` (exact 2D integer cross products over all $\binom{2n}{3}$ triples per layer, uniqueness, and exact $D_4$ orbit count).
   - Completeness certificates are recorded in `upper_bounds/completeness_cert.json`:
     - **`n = 8, 9, 10`**: `certify_2d_completeness.py` (now shipped in the repository root with portable `--kissat` flag) runs Kissat SAT blocking-clause UNSAT checks (`n = 8, 9` single-shot; `n = 10` exhaustive 45-shard row-0 partition; positive control confirms the unblocked formula returns a member of $L(n)$). **Important scope note:** `verify_upper_bounds.py` checks the recorded JSON summary rather than re-running Kissat or checking DRAT/LRAT proof logs. To close that gap without bundling multi-gigabyte proof logs, GitHub Actions CI also runs `indep_enum_col_2d.cpp` live for `n = 8, 9, 10`.
     - **`n = 11, 12`**: Independent column-axis exhaustive C++20 enumerator (`indep_enum_col_2d.cpp`, using dynamic `std::gcd` integer ray-stepping into per-column forbidden-row bitmasks with no precomputed line-mask table, followed by exhaustive 2D integer cross-product post-verification of every enumerated layer) achieves exact 1-to-1 set equality across all 1,120 layers (158 $D_4$ orbits) for `n = 11` and all 4,348 layers (566 $D_4$ orbits) for `n = 12`, matching OEIS `A000755` and `A000769`.
2. **Infeasibility of every minimal forbidden height pattern $P$ (+ positive controls)**:
   - For `n = 8, 9`, `verify_upper_bounds.py` re-proves all forbidden patterns directly in pure Python from $L(n)$.
   - For all `n = 8..12`, `verify_ub_patterns.cpp` (standalone C++20 program sharing zero code with `full_layer_ub.cpp` and using **no $D_4$ symmetry reduction**) independently confirms zero valid layer assignments for all 73 patterns in `minimal_forbidden_patterns` **and** runs positive controls confirming each sharpness height set is feasible (`CONFIRMED FEASIBLE`).
   - Because affine height maps $z \mapsto t \pm c z$ ($c \ge 1$) preserve every collinearity ratio $a : b$, excluding a normalized pattern $P$ excludes all its translated, positively scaled, and reversed copies.
3. **Exhaustive subset exclusion & exact sharpness witnesses**:
   - `verify_upper_bounds.py` asserts every forbidden pattern is strictly increasing of length $\ge 3$, checks all $2^n$ subsets of $\{0, \dots, n-1\}$ to prove no subset of size $> F_{\max}(n)$ avoids every forbidden pattern, verifies exact per-height $z$-layer occupancy (`{h: 2n for h in heights}`) and 3D non-collinearity of all 5 sharpness witnesses, confirms sharpness height sets are not falsely excluded, and confirms adding one extra point on an occupied sharpness layer is rejected.

### 3. Integrity
- `SHA256SUMS.txt` pins the exact SHA-256 hash of every tracked deliverable file in the repository (excluding `.git/`, `lean/.lake/`, and `SHA256SUMS.txt` itself).

### 4. Lean 4.37.1 Formalization & Complete Axiom Audit (`lean/`)
`lean/` provides a zero-dependency **Lean 4.37.1** (`leanprover/lean4:v4.37.1`, no Mathlib) formalization with **zero `sorry` and zero `sorryAx`**, with **every theorem** audited by `lean/A399138/Audit.lean` (`#print axioms`):

1. **Pure standard Lean 4 axioms only** (`[propext, Classical.choice, Quot.sound]`; **no** `native_decide`, **no** compiler trust axioms):
   - `Defs.lean`: `lemma1_upper_bound`, `lemma2_collinear_iff_ratio`, `lemma2_affine_image_forbidden`, and soundness of the `O(k^2 log k)` canonical-direction witness checker (`noThreeInLine_of_checks`).
   - `SubsetCover.lean`: Pure-kernel `decide` verification of all subset-covering witnesses across every size-$(F_{\max}+1)$ subset of $\{0, \dots, n-1\}$, proving `ub_n8` ($\le 124$), `ub_n9` ($\le 157$), `ub_n10` ($\le 195$), `ub_n11` ($\le 236$), and `ub_n12` ($\le 281$) conditionally only on the forbidden pattern lists `pats{n}`.
   - `PatternsN8N9.lean` (soundness layer): All `Mask128` / `UInt64` bit-level lemmas, `forbidMidMask_spec`, `forbidTopMask_spec`, `tripleCompat2D_symm`, `no_hit_mid_of_compat`, `no_hit_top_of_compat`, `no_hit_bot_of_compat`, and `rowsFeasible2_of_layer_disjoint` (no `bv_decide`).
   - `Witnesses.lean` (metadata & ordering): `witness6..16_len`, `sharp8..12_len`, `sharp8..12_fullHeights`, `checkInGrid`, and `checkStrictPt3` use pure kernel `decide`.
2. **Compiled finite evaluations via `native_decide`** (disclosed explicitly via Lean 4.37.1's per-declaration `._native.native_decide.ax_*` axioms in `Audit.lean`; independently re-verified outside Lean by `verify_all.py`, `verify_upper_bounds.py`, and `verify_ub_patterns.cpp`):
   - `PatternsN8N9.lean`: `a8_le_124_from_L8`, `a9_le_157_from_L9`, and positive control `existsPat0134_n9_pos_control`.
   - `Witnesses.lean`: Only the $O(k^2 \log k)$ `checkAllPairs` direction check inside `witness6..16_valid` and `sharp8..12_valid`.
3. **External completeness & larger-`n` exhaustion certificates** (kept outside Lean by design):
   - Unlike Usta (`umitkaanusta/no-three-in-cube`) and hogaku (`hogaku/no-three-in-line-3d`), which formalize 2D layer-enumeration coverage inside Lean itself, `PatternsN8N9.lean` takes `CompleteFullLayers` as an explicit hypothesis certified externally by `certify_2d_completeness.py` (Kissat SAT UNSAT) and `indep_enum_col_2d.cpp` (live in CI for `n = 8, 9, 10`; optional for `n = 11, 12`).
   - Forbidden-pattern infeasibility for `n = 10..12` is independently certified with zero $D_4$ symmetry reduction by `verify_ub_patterns.cpp`.
