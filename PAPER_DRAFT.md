# First Nontrivial Upper Bound $a(13) \le 325$ and Exact Single-Axis Full-Layer Barrier $F_{\max}(8\dots 13)$ for the 3D No-Three-in-Line Problem (`OEIS A399138`)

**Author:** KWOK Chun (Ginkos) · **Version:** `v2.0.0` (January 2, 2027, extending `v1.1.0` of Jan 1, 2027 and `v1.0.1` of Dec 29, 2026)  
**Repository:** https://github.com/ginkos-01/a399138-dual-bounds  
**Prior Zenodo DOI (`v1.0.1` archive):** https://doi.org/10.5281/zenodo.25763835

*(Canonical typeset manuscript: `paper/main.tex` -> `paper/a399138_preprint.pdf`.)*

## Abstract
Let $a(n)$ (`OEIS A399138`) be the maximum size of a subset $S \subseteq \{0, \dots, n-1\}^3$ containing no three collinear points in $\mathbb{R}^3$. Release `v2.0.0` establishes two verified results via zero-floating-point exact-integer computation, independent cross-audits, and a zero-dependency Lean 4.37.1 formalization:

1. **Theorem 1 (First Nontrivial Upper Bound for $n = 13$):**
   $$a(13) \le 325,$$
   improving the trivial ceiling $2 \cdot 13^2 = 338$ by $13$ points and breaking the exact single-axis full-layer barrier $331$ by $6$ points. Across all $84/84$ reduced full-slice height triples $(b_x, b_y, b_z)$ with $0 \le b_x \le b_y \le b_z \le 6$, every compatible layer triple $(L_x, L_y, L_z) \in L(13)^3$ is rejected on at least one axis by three-axis coupling and near-full slice capacity analysis (`1,054.988s`, `0` unresolved triples, zero symmetry assumptions on $S$).
2. **Theorem 2 (Exact Single-Axis Full-Layer Packing Numbers & Barrier):** Generalizing equidistant planar-layer exclusion (Usta, `hexagon:2612.03406v1`, Dec 17, 2026) to arbitrary height subsets $H \subseteq \{0, \dots, n-1\}$, we determine
   $$F_{\max}(8) = 4, \quad F_{\max}(9) = 4, \quad F_{\max}(10) = 5, \quad F_{\max}(11) = 5, \quad F_{\max}(12) = 5, \quad F_{\max}(13) = 6,$$
   giving the sharp single-axis ceilings $124, 157, 195, 236, 281, 331$ via **87** minimized forbidden patterns and **6** verified sharpness witnesses.

The archive also retains independently verified symmetry-stratified CP-SAT/LNS **reference** lower-bound witnesses for $n = 6\dots 16$ ($14{,}211{,}004$ triples checked, $0$ collinear); for $n = 12\dots 16$ ($192, 212, 244, 268, 296$), these are **not** current world records, as stronger constructions were published in December 2026 by Shankar ($a(12)\ge 194, a(13)\ge 222$) and Rasmussen ($a(14)\ge 248, a(15)\ge 284, a(16)\ge 312$).

---

## 1. Introduction and December 2026 Prior Art
Pór and Wood (2007) proved $a(n) = \Theta(n^2)$, with elementary upper bound $a(n) \le 2n^2$. Kudriashov (`arXiv:2609.25133`, Sep 2026) established $a(1), \dots, a(6) = 1, 8, 16, 28, 40, 64$, the prime bound $a(p) \ge p^2$ (giving $a(13) \ge 169$), $a(7) \le 90$, and lower bounds $73, 94, 116, 138, 164$ for $n = 7\dots 11$. Late-2026 published bounds:
- **Lower bounds:** $a(7) \ge 74$ (Zhuang, Dec 2; Nishida, `arXiv:2612.00585`); $a(9) \ge 117$ (Usta, `hexagon:2612.03406v1`, Dec 17); $a(12) \ge 194, a(13) \ge 222, a(14) \ge 242, a(15) \ge 266, a(16) \ge 296$ (Shankar, `github.com/RyGuy108/conjecture-lab`, Dec 21; also R. Chen's Dec 20 pending OEIS draft $a(12) \ge 179$); and $a(14) \ge 248, a(15) \ge 284, a(16) \ge 312$ (Rasmussen, `github.com/knutimon/no-three-in-line-cubes`, Dec 22).
- **Upper bounds:** $a(7) \le 97$ (Withers, Nov 2026); $a(7) \le 90$ (Kudriashov); $a(7) \le 88, a(8) \le 118$ (Lee, `jaewoolee013/A399138-upper-bounds`, Dec 12); $a(9)\le 158, a(10)\le 198, a(11)\le 239$ (Usta, Dec 17); $a(7) \le 80$ (Brian Yu, `hexagon:2612.09183v1`, Zenodo `10.5281/zenodo.25471019`, Dec 21/27); reported $a(7)\le 86, a(8)\le 116, a(9)\le 149, a(10)\le 190, a(11)\le 231$ (ArtificialZeng, `AI-Has-Taste` records 015–016, Dec 22); and $a(12) \le 276$ (hogaku, `hogaku/no-three-in-line-3d`, Zenodo `10.5281/zenodo.25668039`, Dec 26, Lean 4.24.0 + dual C++20, plus C++20 logs for $a(9)\le 153, a(10)\le 190, a(11)\le 231$). No prior nontrivial upper bound below $338$ had been established for $n = 13$.

---

## 2. Theorem 1: First Nontrivial Upper Bound $a(13) \le 325$
Let $S \subseteq \{0, \dots, n-1\}^3$ be no-three-in-line with $|S| > n(2n - 1)$ (for $n = 13$, $|S| \ge 326$). By pigeonhole, each axis contains at least one full ($2n$-point) slice. Applying cube isometries $B_3$ maps one full slice per axis to $(b_x, b_y, b_z)$ with $0 \le b_x \le b_y \le b_z \le \lfloor (n-1)/2 \rfloor$ ($\binom{6+3}{3} = 84$ reduced triples for $n = 13$).

For each compatible triple $(L_x, L_y, L_z) \in L(n)^3$ agreeing on the three pairwise intersection lines, every parallel slice $c \neq b_\alpha$ along axis $\alpha \in \{x, y, z\}$ satisfies a residual capacity upper bound ($\le 2n$, $\le 2n-1$, or $\le 2n-2$ via exact-integer `NearFullSolver`). If the sum of slice bounds is $\le n(2n-1)$, the triple is rejected (`directional_reject_of_excess`). Otherwise, `L_far` two-branch splits branch on whether a distant candidate slice achieves full $2n$-point occupancy (`lfar_case_split_sound`). Cube stabilizer orbits $\mathrm{Stab}_{B_3}(b_x, b_y, b_z)$ (verified orders `6, 4, 48`) eliminate redundant isomorphic triples.

| Chunk | Matched | Sym. skip | Valid | Prune `x` | Prune `y` | Prune `z` | `L_far` inst. | Unres. | Time (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `[1..1]` `(0,0,0)` | 520,095 | 346,585 | 173,510 | 65,188 | 44,779 | 63,543 | 766 / 372,297 | 0 | 429.061 |
| `[2..15]` | 2,532,612 | 438,158 | 437,882 | 127,060 | 123,870 | 186,952 | 6,187 / 282,366 | 0 | 508.411 |
| `[16..84]` | 19,417,694 | 9,451,361 | 394,902 | 179,605 | 116,101 | 99,196 | 2,672 / 52,386 | 0 | 117.516 |
| **Total (84/84)** | **22,470,401** | **10,236,104** | **1,006,294** | **371,853** | **284,750** | **349,691** | **9,625 / 707,049** | **0** | **1,054.988** |

Fast sanity runs of the identical binary reproduce $a(9) \le 153$ (`0.868s`), $a(10) \le 190$ (`5.243s`), and $a(11) \le 231$ (`6.615s`), all with `0` unresolved triples.

---

## 3. Theorem 2: Exact Single-Axis Full-Layer Barrier ($n = 8\dots 13$)
Via $a(n) \le 2n^2 - (n - F_{\max}(n))$ and affine/reflection invariance $(a+b)p_1 = bp_0 + ap_2$ under $z \mapsto t \pm cz$ ($c \ge 1$):

| $n$ | $\|L(n)\|$ | $D_4$ orbits | Valid `1:1` | Valid `1:2` | $F_{\max}(n)$ | Barrier | Best $a(n)\le$ | Sharpness heights | Min. pats |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 8 | 380 | 57 | 0 | 4,834 | **4** | **124** | 118 (Lee) / 116 (ArtificialZeng) | `[0,1,3,4]` | 1 |
| 9 | 368 | 51 | 0 | 3,596 | **4** | **157** | 153 (hogaku) / 149 (ArtificialZeng) | `[0,1,3,4]` | 3 |
| 10 | 1,135 | 156 | 32 | 26,242 | **5** | **195** | 190 (ArtificialZeng, hogaku) | `[0,1,2,7,8]` | 11 |
| 11 | 1,120 | 158 | 24 | 23,320 | **5** | **236** | 231 (ArtificialZeng, hogaku) | `[0,1,3,8,10]` | 16 |
| 12 | 4,348 | 566 | 26 | 456,046 | **5** | **281** | 276 (hogaku) | `[0,1,2,7,11]` | 42 |
| 13 | 3,622 | 499 | 92 | 145,428 | **6** | **331** | **325 (Theorem 1)** | `[0,1,3,8,10,11]` | 14 |

At $n = 13$, the smaller layer set $|L(13)| = 3{,}622$ admits a 156-point, 6-layer sharpness witness on `[0,1,3,8,10,11]` ($\binom{156}{3} = 620{,}620$ triples, 0 collinear), lifting $F_{\max}$ from 5 to 6; meanwhile only 14 minimized forbidden patterns cover all $\binom{13}{7} = 1{,}716$ seven-element height subsets. All 87 patterns are stored in `upper_bounds/ub_report_n{8..13}.json` and Appendix A of `paper/main.tex`.

---

## 4. Verified Reference Lower-Bound Witnesses (`n = 6..16`)
All 11 witnesses in `witnesses/a399138_n{6..16}.json` (`14,211,004` triples, 0 collinear) are verified by `verify_all.py`; `n = 12..16` are **reference constructions, not world records**:

| $n$ | Our $M$ | $M/n^2$ | $\|Stab(S)\|$ | Best Published (Dec 2026) | Triples checked |
|---:|---:|---:|---:|---|---:|
| 12 | 192 | 1.333 | 12 | 194 (Shankar) | 1,161,280 |
| 13 | 212 | 1.254 | 24 | 222 (Shankar) | 1,565,620 |
| 14 | 244 | 1.245 | 24 | 248 (Rasmussen) | 2,391,444 |
| 15 | 268 | 1.191 | 24 | 284 (Rasmussen) | 3,172,316 |
| 16 | 296 | 1.156 | 24 | 312 (Rasmussen) | 4,278,680 |

---

## 5. Verification Chain & Lean 4.37.1 Formalization
1. **Completeness of $L(8)\dots L(13)$**: `certify_2d_completeness.py` backs `n = 8..10` via Kissat UNSAT (recorded in `upper_bounds/completeness_cert.json`). Rewritten `indep_enum_col_2d.cpp` (32-byte column-packed `ColMask` built directly from exact 2D integer cross products, zero `gcd`, zero $D_4$ symmetry, exhaustive cross-product post-checks) runs live in CI for `n = 8..11` (`n=11: 9.13s`), matches `L(12)` (`109.28s`), and certifies `L(13)` across 4 disjoint col-0 shards (`309 + 793 + 1,916 + 604 = 3,622`, `499` orbits, `0` invalid, `1,023.915s`), matching OEIS `A000755`/`A000769`.
2. **Forbidden patterns & witnesses**: `verify_ub_patterns.cpp` (no $D_4$ symmetry) confirms all `87/87` forbidden patterns (`n = 13: 55.10s`) and `6/6` sharpness height sets. `verify_upper_bounds.py` verifies all $2^n$ subsets, exact $z$-layer occupancies, and negative controls. `verify_all.py` verifies all 11 reference witnesses.
3. **Audit of `three_axis_ub.cpp` (`a(13) <= 325`)**:
   - `--selftest`: all 5 internal cross-checks PASS.
   - Live `n = 13` ablations: `[80..84] --no-stab --no-lfar` (`19,448` valid, `0` unresolved, `5.16s`) and `[14..28] --no-lfar` (`67,666` valid, `0` unresolved, `5.56s`) both PASS.
   - `audit_three_axis_kissat.py` (`upper_bounds/three_axis_audit_n13.json`, zero shared code with `three_axis_ub.cpp`): exact $\mathrm{Stab}_{B_3}$ orders `(6, 4, 48)`, naive 3D cross-product projection check (`12x3` + full `13^3` sweep, `0` mismatches), Kissat Sinz positive (`25` pts) and negative controls, `24/24` stratified canonical `n = 13` triples rejected across 6 centers, and `4/4` distinct `(0,0,0)` triples explicitly entering the `L_far` two-branch split after proving 1 base-dead slice (`1` SAT, `31` UNSAT, `9` trivial UNSAT, `4` `L_far` splits, `0` discrepancies, `18.94s`).
4. **Lean 4.37.1 (`lean/`, zero Mathlib, zero `sorry`, zero `sorryAx`)**: `Defs.lean`, `SubsetCover.lean` (`ub_n8..ub_n13`), and **new** `ThreeAxis.lean` (7 reduction/projection/`L_far` soundness theorems) — all **16** core theorems — depend **only** on `[propext, Classical.choice, Quot.sound]`. `PatternsN8N9.lean` and `Witnesses.lean` (`witness6..16_*`, `sharp8..13_*`) are audited in `Audit.lean`. Finite `n = 13` search remains external to Lean, cross-audited above.

## 6. Provenance
Developed with AI assistance (Antigravity / Gemini coding agent) under human direction; every claim reduces to standalone exact-integer verifiers and Lean 4.37.1 proofs. See `PROVENANCE.md`.

## References
1. OEIS Foundation, *A399138*, *A000755*, *A000769*.
2. A. Pór and D. R. Wood, *No-three-in-line-in-3D*, Algorithmica **47** (2007), 481–488.
3. A. Kudriashov, `arXiv:2609.25133` (Sep 2026); `github.com/iwasborninbali/oeis-A399138`.
4. E. Withers, $a(7) \le 97$ (Nov 2026, cited on OEIS `A399138`).
5. Z. Zhuang (Dec 2, 2026, OEIS `A399138`); N. Nishida, `arXiv:2612.00585` (Dec 2026, Prop. 5 & Appendix A).
6. J. Lee (Lee Jaewoo), `github.com/jaewoolee013/A399138-upper-bounds` (Dec 12, 2026).
7. U. K. Usta, `hexagon:2612.03406v1`; `github.com/umitkaanusta/no-three-in-cube` (Dec 17, 2026).
8. R. Shankar, `github.com/RyGuy108/conjecture-lab` (Dec 21, 2026).
9. B. Yu (Byeonghoon / Brian Yu), `hexagon:2612.09183v1`, Zenodo `10.5281/zenodo.25471019` (Dec 21/27, 2026).
10. ArtificialZeng, `github.com/ArtificialZeng/AI-Has-Taste`, records 015–016 (Dec 22, 2026).
11. K.-M. Rasmussen, `github.com/knutimon/no-three-in-line-cubes` (Dec 22, 2026).
12. hogaku, `github.com/hogaku/no-three-in-line-3d`, Zenodo `10.5281/zenodo.25668039` (Dec 26, 2026).
