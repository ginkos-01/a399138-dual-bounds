# Tightened Upper Bounds and Frontier Lower Bounds for the 3D No-Three-in-Line Problem (`OEIS A399138`)

**Status:** Draft preprint (Dec 2026) — all numerical claims verified by zero-dependency exact-integer scripts included in this archive.

## Abstract
Let $a(n)$ (`OEIS A399138`) be the maximum size of a subset $S \subseteq \{0, \dots, n-1\}^3$ containing no three collinear points in $\mathbb{R}^3$. We generalize the planar-layer exclusion method of Usta (`hexagon:2612.03406v1`, Dec 2026) from equidistant progressions to **arbitrary height subsets** $H \subseteq \{0, \dots, n-1\}$, determining the exact maximum number $F_{\max}(n)$ of simultaneously realizable full ($2n$-point) parallel layers for $n = 8, 9, 10, 11, 12$. This yields the certified upper bounds:
$$a(8) \le 124, \quad a(9) \le 157, \quad a(10) \le 195, \quad a(11) \le 236, \quad a(12) \le 281,$$
strictly improving the previously published bounds $a(9) \le 158$, $a(10) \le 198$, and $a(11) \le 239$, and establishing the first nontrivial upper bound for $n = 12$ (7 below the elementary ceiling $2n^2 = 288$). On the lower-bound side, symmetry-stratified CP-SAT and residual LNS searches produce verified frontier witnesses establishing:
$$a(12) \ge 192, \quad a(13) \ge 212, \quad a(14) \ge 244, \quad a(15) \ge 268, \quad a(16) \ge 296.$$
Every upper-bound certificate and lower-bound witness is independently verified in exact integer arithmetic with zero floating-point operations.

---

## 1. Introduction and Prior Art
Pór and Wood (2007) proved that $a(n) = \Theta(n^2)$, with the elementary upper bound $a(n) \le 2n^2$ arising from the $n^2$ axis-parallel lines each carrying at most two points. Kudriashov (`arXiv:2609.25133`, 2026) established the exact values $a(1), \dots, a(6) = 1, 8, 16, 28, 40, 64$ and published witnesses for $a(7) \ge 73$, $a(8) \ge 94$, $a(9) \ge 116$, $a(10) \ge 138$, $a(11) \ge 164$. Subsequent Dec 2026 improvements established:
- Lower bounds: $a(7) \ge 74$ (Zhuang, Dec 2, 2026), $a(9) \ge 117$ (Usta, `hexagon:2612.03406v1`, Dec 17, 2026).
- Upper bounds: $a(7) \le 80$ (`hexagon:2612.09183v1`, Dec 21/27, 2026; earlier `90` by Kudriashov and `97` by Withers); $a(9) \le 158$, $a(10) \le 198$, $a(11) \le 239$ (Usta, Dec 17, 2026, via excluding equidistant 3- or 4-term arithmetic progressions of full planar layers).

No lower bounds or nontrivial upper bounds had been published for $n \ge 12$ prior to this release.

---

## 2. Generalized Non-Equidistant Planar-Layer Exclusion

### Lemma 1 (Layer-Count Upper Bound)
For every $n \ge 1$, let $L(n)$ be the set of all $2n$-point subsets of $\{0, \dots, n-1\}^2$ with no three collinear (`|L(n)| = A000755(n)`). Let $F_{\max}(n)$ be the largest integer $k$ such that there exist heights $0 \le z_0 < \dots < z_{k-1} \le n-1$ and layers $S_0, \dots, S_{k-1} \in L(n)$ whose stacked union $\bigcup_{i=0}^{k-1} (S_i \times \{z_i\})$ contains no three collinear points in $\mathbb{R}^3$. Then:
$$a(n) \le 2n^2 - (n - F_{\max}(n)).$$
*Proof.* Every horizontal slice $\{z = c\}$ holds at most $2n$ points (at most two per row). At most $F_{\max}(n)$ slices achieve $2n$; each of the remaining $n - F_{\max}(n)$ slices holds at most $2n - 1$. $\square$

### Lemma 2 (Affine Invariance of Forbidden Height Patterns)
Three points $(p_0, z_0), (p_1, z_1), (p_2, z_2)$ with $z_0 < z_1 < z_2$ are collinear if and only if
$$(a + b)\,p_1 = b\,p_0 + a\,p_2,$$
where $a = (z_1 - z_0)/g$, $b = (z_2 - z_1)/g$, and $g = \gcd(z_1 - z_0, z_2 - z_1)$. This relation is invariant under all affine height maps $z \mapsto t + c z$ ($c \ge 1$) and reversal $z \mapsto t - c z$ (which swaps $a \leftrightarrow b$). Consequently, if a normalized height pattern $P = (0, p_1, \dots, p_{m-1})$ with $\gcd(p_1, \dots, p_{m-1}) = 1$ admits no valid layer assignment in $L(n)$, then **no** subset $H \subseteq \{0, \dots, n-1\}$ containing any affine/reflected image $t \pm c P$ can hold $|H|$ full layers.

*(Note: vertical collinearity $p_0 = p_1 = p_2$ is automatically captured by $(a+b)p_1 = b p_0 + a p_2$ whenever $p_0 = p_2$.)*

### Theorem 1 (Exact $F_{\max}(n)$ for $n = 8..12$)
The exact values of $F_{\max}(n)$ and resulting upper bounds on $a(n)$ are:

| $n$ | $\|L(n)\|$ | $D_4$ orbits | Valid `1:1` triples | Valid `1:2` triples | $F_{\max}(n)$ (exact) | $a(n) \le$ | Prior UB | Sharpness heights | Min. forbidden pats |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 8 | 380 | 57 | 0 | 4,834 | **4** | **124** | — ($2n^2=128$) | `[0,1,3,4]` | 1 |
| 9 | 368 | 51 | 0 | 3,596 | **4** | **157** | 158 (Usta) | `[0,1,3,4]` | 3 |
| 10 | 1,135 | 156 | 32 | 26,242 | **5** | **195** | 198 (Usta) | `[0,1,2,7,8]` | 11 |
| 11 | 1,120 | 158 | 24 | 23,320 | **5** | **236** | 239 (Usta) | `[0,1,3,8,10]` | 16 |
| 12 | 4,348 | 566 | 26 | 456,046 | **5** | **281** | — ($2n^2=288$) | `[0,1,2,7,11]` | 42 |

Notice why our method strictly beats equidistant-progression bounds:
- At $n = 9$, `[0,1,2]` forbids 3-APs ($r_3(9) = 5$, giving $158$). Adding just **two** non-equidistant forbidden patterns — `[0, 1, 3, 7]` and `[0, 1, 5, 6, 8]` — eliminates both 5-element 3-AP-free sets `(0,1,3,7,8)` and `(0,1,5,6,8)`, lowering $F_{\max}(9)$ from $5$ to $4$ and giving $a(9) \le 157$.
- At $n = 10, 11, 12$, the elementary 3-AP exclusion fails (there exist 32, 24, and 26 valid `1:1` triples, respectively), yet excluding `[0,1,2,3]` together with compact non-equidistant 4-, 5-, and 6-layer patterns drops $F_{\max}$ far below $r_4(n)$ ($8 \to 5$ at $n=10,11,12$).

*(Explicit minimized forbidden pattern lists and full sharpness-witness coordinates are stored in `upper_bounds/ub_report_n{8..12}.json`.)*

---

## 3. Verified Frontier Lower-Bound Witnesses (`n = 12..16`)
We searched all 33 conjugacy classes of subgroups of the cube symmetry group $B_3$ (order 48) using exact orbit CP-SAT (`sym_cpsat_3d.py`) followed by orbit-space and unrestricted residual CP-SAT LNS (`orbit_lns_3d.py`, `cpsat_lns_3d.py`). High-density solutions cluster in two subgroups: `class=27` ($|H|=12$) and `class=30` ($|H|=24$).

| $n$ | $M$ | $M/n^2$ | $\|Stab(S)\|$ | Stratum | Triples checked | Axis profile |
|---:|---:|---:|---:|---|---:|---|
| 12 | **192** | 1.333 | 12 | `class=27` | 1,161,280 | `[19,20,14,15,13,15,15,13,15,14,20,19]` |
| 13 | **212** | 1.254 | 24 | `class=30` | 1,565,620 | `[18,20,16,16,16,18,4,18,16,16,16,20,18]` |
| 14 | **244** | 1.245 | 24 | `class=30` | 2,391,444 | `[22,20,26,12,18,18,6,6,18,18,12,26,20,22]` |
| 15 | **268** | 1.191 | 24 | `class=30` | 3,172,316 | `[26,20,24,22,10,14,14,8,14,14,10,22,24,20,26]` |
| 16 | **296** | 1.156 | 24 | `class=30` | 4,278,680 | `[22,24,14,22,18,14,16,18,18,16,14,18,22,14,24,22]` |

Archive `witnesses/` also includes verified witnesses for $n = 6..11$: `64` (exact optimum), `73`, `94` (asymmetric tie), `116` (`class=27` optimum), `138` (tie), and `164` (tie), totaling **14,211,004** exhaustively verified triples with 0 collinearities.

---

## 4. Three-Link Zero-Trust Verification Chain
No claim depends on trusting any heuristic, search solver, or symmetry reduction:
1. **Completeness of $L(n)$**: Certified by Kissat 4.0.5 SAT UNSAT blocking-clause runs with positive controls (`n = 8, 9` single-shot; `n = 10` exhaustive 45-shard row-0 partition) and by an independent column-axis exhaustive C++20 enumerator (`indep_enum_col_2d.cpp`, dynamic integer cross products, no line-mask table) matching `layers_n{11,12}.txt` element-for-element and agreeing with OEIS `A000755`/`A000769`.
2. **Infeasibility of all 73 forbidden patterns**: Confirmed by standalone `verify_ub_patterns.cpp` with **no $D_4$ symmetry reduction** (and additionally re-proved in pure Python inside `verify_upper_bounds.py` for $n = 8, 9$).
3. **Exhaustive subset coverage & witnesses**: `verify_upper_bounds.py` checks all $2^n$ subsets of $\{0,\dots,n-1\}$, validates every 2D layer via $\binom{2n}{3}$ exact cross products, checks every sharpness witness in 3D, and runs negative tests. `verify_all.py` checks all lower-bound witnesses via both $O(k^2)$ direction buckets and exhaustive $O(k^3)$ cross products.
4. **Lean 4.37.1 formalization (`lean/`, zero Mathlib, zero `sorry`)**: `Defs.lean` and `SubsetCover.lean` formalize Lemmas 1–2 and all five subset-covering theorems `ub_n8..ub_n12` using only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, pure kernel `decide`). `PatternsN8N9.lean` proves `a8_le_124_from_L8` and `a9_le_157_from_L9` from `CompleteFullLayers` (with pure-axiom bit-mask soundness and `native_decide` on the finite layer-tuple checks, explicitly audited in `Audit.lean`), and `Witnesses.lean` checks `witness6..16` and `sharp8..12`.

---

## 5. Provenance Statement
Search, exclusion, formalization, and verification software, as well as manuscript drafts, were produced with AI assistance (Antigravity / Gemini coding agent) under human direction and verification constraints. Following `arXiv:2609.25133` and `hexagon:2612.03406v1`, every result is published as a self-contained, independently machine-verifiable exact-integer artifact requiring zero trust in AI outputs. See `PROVENANCE.md` for full details.

## References
1. OEIS Foundation, *A399138* (`https://oeis.org/A399138`), *A000755*, *A000769*.
2. A. Pór and D. R. Wood, *No-Three-in-Line-in-3D*, Algorithmica 47 (2007), 481–488.
3. A. Kudriashov, *Certified computations on no-three-in-line problems: exact values and witnesses in the cube, and the Guy-Kelly count in the plane*, `arXiv:2609.25133` (2026).
4. N. Nishida, *Computer-verified results on the binary rank of Kronecker powers and on point sets with no three collinear in the $7 \times 7 \times 7$ grid*, `arXiv:2612.00585` (2026).
5. U. K. Usta, *Improved bounds for the no-three-in-line problem in three-dimensional grids*, `hexagon:2612.03406v1` (Dec 17, 2026).
6. *At most 80 points in a $7 \times 7 \times 7$ grid with no three in line*, `hexagon:2612.09183v1` (Dec 21/27, 2026).
