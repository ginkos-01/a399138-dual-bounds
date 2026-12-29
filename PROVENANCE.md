# Provenance & Zero-Trust Verification Statement

## Transparency Disclosure (AI & Tool Use)
Following the community norms established in recent OEIS `A399138` literature (e.g., Kudriashov, `arXiv:2609.25133`; Usta, `hexagon:2612.03406v1`, Dec 2026), this archive discloses AI involvement explicitly:

- **Human contributor role**: Selected the problem direction (`OEIS A399138`), set strict zero-floating-point and independent-verification requirements, and requested fully reproducible, machine-checkable results.
- **AI assistant role (Antigravity / Gemini coding agent)**: Surveyed published December 2026 bounds, designed and implemented the C++20/Python search and exclusion engines (`full_layer_ub.cpp`, `sym_cpsat_3d.py`, `orbit_lns_3d.py`, `cpsat_lns_3d.py`, `no3in3d_engine.cpp`), ran the computations, built the independent zero-dependency verifiers, and drafted this documentation.
- **No unverified human or AI claims**: No mathematical bound or configuration in this archive requires trusting the AI, any LLM output, any heuristic search code, or any symmetry-reduction shortcut.

## Why Zero Trust Holds Here (Three-Link Verification Chain)

Every single mathematical claim in this archive reduces to finite, exact-integer computations verifiable from scratch in minutes on commodity hardware:

### 1. Lower-Bound Witnesses (`a(n) >= M` for `n = 6..16`)
- **Object**: Explicit sorted integer coordinate lists in `witnesses/a399138_n*.json`.
- **Independent Verifier**: `verify_all.py` (pure Python 3 standard library, zero external dependencies, shares zero code with any solver).
- **Checks performed**:
  1. Exact integer types, bounds `[0, n-1]^3`, and uniqueness.
  2. $O(k^2)$ canonical integer direction buckets per anchor point (via exact `math.gcd`).
  3. Exhaustive $O(k^3)$ 3D integer cross products $(p_2 - p_1) \times (p_3 - p_1) \neq (0, 0, 0)$ over all $\binom{M}{3}$ triples (**14,211,004 triples checked, 0 collinear**).
  4. Exact stabilizer order over all 48 cube symmetries $B_3$ and axis layer-profile consistency.
  5. Built-in negative test: inserts one unused point into the certified optimum `n = 6, M = 64` and asserts rejection.

### 2. Certified Upper Bounds (`a(n) <= 2n^2 - (n - F_max(n))` for `n = 8..12`)
A horizontal slice $\{z = c\} \cap [n]^3$ holds at most $2n$ points (two per row). If at most $F_{\max}(n)$ slices can attain the full $2n$ points simultaneously, then at least $n - F_{\max}(n)$ slices hold at most $2n - 1$ points, giving:
$$a(n) \le 2n^2 - (n - F_{\max}(n)).$$
This proof decomposes into three independent, auditable links:

1. **Completeness & validity of full planar layers $L(n)$**:
   - Every layer in `upper_bounds/layers_n{n}.txt` is independently validated by `verify_upper_bounds.py` (exact 2D integer cross products over all $\binom{2n}{3}$ triples per layer, uniqueness, and exact $D_4$ orbit count).
   - Completeness against the mathematical definition (all subsets of $[n]^2$ with $\ge 2$ points per row and no three collinear) is certified in `upper_bounds/completeness_cert.json`:
     - **`n = 8, 9, 10`**: Direct Kissat 4.0.5 SAT UNSAT proof after blocking all members of $L(n)$ (`n = 8, 9` single-shot; `n = 10` exhaustive 45-shard row-0 partition; positive control confirms unblocked formula is SAT and returns a member of $L(n)$).
     - **`n = 11, 12`**: Independent column-axis exhaustive C++20 enumerator (`indep_enum_col_2d.cpp`, using dynamic integer cross products and no line-mask table) achieving exact 1-to-1 set equality across all 1,120 layers (158 $D_4$ orbits) for `n = 11` and all 4,348 layers (566 $D_4$ orbits) for `n = 12`, matching OEIS `A000755` and `A000769`.
2. **Infeasibility of every listed minimal forbidden height pattern $P$**:
   - For `n = 8, 9`, `verify_upper_bounds.py` re-proves all forbidden patterns directly in pure Python from $L(n)$.
   - For all `n = 8..12`, `verify_ub_patterns.cpp` (standalone ~260-line C++20 program sharing zero code with `full_layer_ub.cpp` and using **no $D_4$ symmetry reduction**) independently confirms zero valid layer assignments for every single pattern in `minimal_forbidden_patterns`.
   - Because affine height maps $z \mapsto t \pm c z$ ($c \ge 1$) preserve every collinearity ratio $a : b$, excluding a normalized pattern $P$ excludes all its translated, positively scaled, and reversed copies.
3. **Exhaustive subset exclusion & sharpness witnesses**:
   - `verify_upper_bounds.py` checks all $2^n$ subsets of $\{0, \dots, n-1\}$ to prove no subset of size $> F_{\max}(n)$ avoids every forbidden pattern.
   - For every `n = 8..12`, an explicit sharpness witness of $F_{\max}(n)$ stacked full layers is verified via exhaustive 3D integer cross products (`0` collinear triples), confirming `F_max(n)` is **exact** — not merely an upper bound.
   - Built-in negative tests confirm that sharpness height sets are **not** falsely excluded by the forbidden patterns and that adding one extra point to a sharpness witness is rejected.

### 3. Integrity
- `SHA256SUMS.txt` pins the exact SHA-256 hash of every witness file, layer file, JSON report, completeness certificate, Lean 4 source file, verifier script, and document in this release (excluding ephemeral `lean/.lake/` build caches).

### 4. Lean 4.37.1 Formalization & Axiom Audit (`lean/`)
To eliminate any risk of subtle algebraic, indexing, or boundary errors in the reduction from planar-layer exclusions to global cube upper bounds, the archive includes a zero-dependency **Lean 4.37.1** (`leanprover/lean4:v4.37.1`, no Mathlib) formalization with **zero `sorry` and zero `sorryAx`**, audited explicitly by `lean/A399138/Audit.lean` (`#print axioms`):

1. **Pure standard Lean 4 axioms only** (`[propext, Classical.choice, Quot.sound]`; **no** `native_decide`, **no** compiler trust axioms):
   - `Defs.lean`: `lemma1_upper_bound`, `lemma2_collinear_iff_ratio`, `lemma2_affine_image_forbidden`, and soundness of the `O(k^2 log k)` canonical-direction witness checker (`noThreeInLine_of_checks`).
   - `SubsetCover.lean`: Pure-kernel `decide` verification of all subset-covering witnesses across every size-$(F_{\max}+1)$ subset of $\{0, \dots, n-1\}$, proving `ub_n8` ($\le 124$), `ub_n9` ($\le 157$), `ub_n10` ($\le 195$), `ub_n11` ($\le 236$), and `ub_n12` ($\le 281$) conditionally only on the forbidden pattern lists `pats{n}`.
   - `PatternsN8N9.lean` (soundness layer): All `Mask128` / `UInt64` bit-level lemmas, `forbidMidMask_spec`, `forbidTopMask_spec`, `tripleCompat2D_symm`, `no_hit_mid_of_compat`, `no_hit_top_of_compat`, `no_hit_bot_of_compat`, and `rowsFeasible2_of_layer_disjoint` (no `bv_decide`).
2. **Compiled finite evaluations via `native_decide`** (disclosed explicitly via Lean 4.37.1's per-declaration `._native.native_decide.ax_*` axioms in `Audit.lean`; independently re-verified outside Lean by `verify_all.py`, `verify_upper_bounds.py`, and `verify_ub_patterns.cpp`):
   - `PatternsN8N9.lean`: `a8_le_124_from_L8` (`noTriple11_n8_ok`), `a9_le_157_from_L9` (`noTriple11_n9_ok`, `noPat0137_n9_ok`, `noPat01568_n9_ok`), and positive control `existsPat0134_n9_pos_control`.
   - `Witnesses.lean`: `witness6..16_valid` and `sharp8..12_valid` (`_len` theorems use pure kernel `decide`).
3. **External completeness & larger-`n` exhaustion certificates** (kept outside Lean by design):
   - Completeness of `L(8)..L(10)` is certified by Kissat 4.0.5 SAT UNSAT blocking-clause proofs (`upper_bounds/completeness_cert.json`).
   - Completeness of `L(11), L(12)` is certified by the independent column-axis C++20 enumerator (`indep_enum_col_2d.cpp`), matching OEIS `A000755`/`A000769`.
   - Forbidden-pattern infeasibility for `n = 10..12` is independently certified with zero $D_4$ symmetry reduction by `verify_ub_patterns.cpp`.
