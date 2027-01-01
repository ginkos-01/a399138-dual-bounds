# Exact Full-Layer Packing Numbers and the Single-Axis Exclusion Barrier for the 3D No-Three-in-Line Problem (`OEIS A399138`)

**Author:** KWOK Chun (Ginkos) · **Version:** `v1.1.0` (January 2027, revising `v1.0.1` of Dec 29, 2026)  
**Repository:** https://github.com/ginkos-01/a399138-dual-bounds  
**Zenodo DOI (`v1.0.1` archive):** https://doi.org/10.5281/zenodo.25763835

## Abstract
Let $a(n)$ (`OEIS A399138`) be the maximum size of a subset $S \subseteq \{0, \dots, n-1\}^3$ containing no three collinear points in $\mathbb{R}^3$. We generalize the equidistant planar-layer exclusion method of Usta (`hexagon:2612.03406v1`, Dec 17, 2026) to **arbitrary height subsets** $H \subseteq \{0, \dots, n-1\}$, determining the exact maximum number $F_{\max}(n)$ of simultaneously realizable full ($2n$-point) parallel layers for every $n \in \{8, 9, 10, 11, 12\}$:
$$F_{\max}(8) = 4, \quad F_{\max}(9) = 4, \quad F_{\max}(10) = 5, \quad F_{\max}(11) = 5, \quad F_{\max}(12) = 5.$$
Via $a(n) \le 2n^2 - (n - F_{\max}(n))$, this yields the exact single-axis full-layer ceilings
$$a(8) \le 124, \quad a(9) \le 157, \quad a(10) \le 195, \quad a(11) \le 236, \quad a(12) \le 281,$$
tightening Usta's equidistant bounds ($158, 198, 239$) to the sharpest possible limit of single-axis full-layer exclusion. Because each $F_{\max}(n)$ is attained by a verified $F_{\max}(n)$-layer 3D sharpness witness, this establishes a **rigorous structural barrier**: single-axis full-layer exclusion alone cannot improve past these ceilings by even one point. Tighter December 2026 upper bounds on $a(n)$ published independently on GitHub — $a(8) \le 118$ (Lee) / $116$ (ArtificialZeng), $a(9) \le 153$ (hogaku) / $149$ (ArtificialZeng), $a(10) \le 190$, $a(11) \le 231$, and $a(12) \le 276$ (hogaku) — overcome this barrier via multi-axis full-section coupling and/or near-full $(2n-1)$-point layer analysis.

For completeness, the archive also bundles independently verified symmetry-stratified CP-SAT/LNS **reference** lower-bound witnesses for $n = 6\dots 16$ ($14{,}211{,}004$ triples checked, $0$ collinear); for $n = 12\dots 16$ ($192, 212, 244, 268, 296$), these are **not** current world records, as stronger constructions were published on December 21–22, 2026 by Shankar ($a(12)\ge 194, a(13)\ge 222$) and Rasmussen ($a(14)\ge 248, a(15)\ge 284, a(16)\ge 312$).

---

## 1. Introduction and December 2026 Prior Art
Pór and Wood (2007) proved $a(n) = \Theta(n^2)$, with elementary upper bound $a(n) \le 2n^2$. Kudriashov (`arXiv:2609.25133`, Sep 2026) established $a(1), \dots, a(6) = 1, 8, 16, 28, 40, 64$, the prime bound $a(p) \ge p^2$ (Prop. 3.1, giving $a(13) \ge 169$), $a(7) \le 90$, and lower bounds $73, 94, 116, 138, 164$ for $n = 7\dots 11$. Subsequent late-2026 results include:
- **Lower bounds:** $a(7) \ge 74$ (Zhuang, Dec 2, 2026, OEIS `A399138`; Nishida, `arXiv:2612.00585`, Dec 2026, Prop. 5 & Appendix A); $a(9) \ge 117$ (Usta, `hexagon:2612.03406v1`, Dec 17, 2026); $a(12) \ge 194, a(13) \ge 222, a(14) \ge 242, a(15) \ge 266, a(16) \ge 296$ (Shankar, `github.com/RyGuy108/conjecture-lab`, Dec 21, 2026; note also R. Chen's Dec 20 pending OEIS draft $a(12) \ge 179$); and $a(14) \ge 248, a(15) \ge 284, a(16) \ge 312$ (Rasmussen, `github.com/knutimon/no-three-in-line-cubes`, Dec 22, 2026, extending through $n = 24$).
- **Upper bounds:** $a(7) \le 97$ (Withers, Nov 2026), $a(7) \le 90$ (Kudriashov), $a(7) \le 88$ and $a(8) \le 118$ (Lee Jaewoo, `github.com/jaewoolee013/A399138-upper-bounds`, Dec 12, 2026); $a(9) \le 158, a(10) \le 198, a(11) \le 239$ (Usta, Dec 17, 2026, equidistant full-layer progressions in Lean 4); $a(7) \le 80$ (Brian Yu / Byeonghoon Yu, `hexagon:2612.09183v1`, Zenodo `10.5281/zenodo.25471019`, Dec 21/27, 2026); reported $a(7) \le 86, a(8) \le 116, a(9) \le 149, a(10) \le 190, a(11) \le 231$ (ArtificialZeng, `github.com/ArtificialZeng/AI-Has-Taste` records 015–016, Dec 22, 2026); and $a(12) \le 276$ (hogaku, `github.com/hogaku/no-three-in-line-3d`, Zenodo `10.5281/zenodo.25668039`, Dec 26, 2026, Lean 4.24.0 + dual C++20, plus C++20 logs for $a(9)\le 153, a(10)\le 190, a(11)\le 231$ and a rational single-plane LP barrier at $276$).

---

## 2. Exact Full-Layer Packing Numbers and Barrier (`n = 8..12`)

### Lemma 1 (Layer-Count Upper Bound)
For $n \ge 1$, let $L(n)$ be the set of all $2n$-point subsets of $\{0, \dots, n-1\}^2$ with no three collinear (`|L(n)| = A000755(n)`), and let $F_{\max}(n)$ be the largest $k$ such that there exist heights $0 \le z_0 < \dots < z_{k-1} \le n-1$ and layers $S_0, \dots, S_{k-1} \in L(n)$ whose stacked union $\bigcup_i (S_i \times \{z_i\})$ contains no three collinear points in $\mathbb{R}^3$. Then $a(n) \le 2n^2 - (n - F_{\max}(n))$.

### Lemma 2 (Affine Invariance of Forbidden Height Patterns)
Three points $(p_0, z_0), (p_1, z_1), (p_2, z_2)$ with $z_0 < z_1 < z_2$ are collinear iff $(a+b)p_1 = bp_0 + ap_2$, where $g = \gcd(z_1-z_0, z_2-z_1)$, $a = (z_1-z_0)/g$, $b = (z_2-z_1)/g$. This condition is invariant under $z \mapsto t + cz$ ($c \ge 1$) and reflection $z \mapsto t - cz$ (swapping $a \leftrightarrow b$). Hence excluding a normalized pattern $P$ excludes all its affine and reflected copies.

### Theorem 1 (Exact $F_{\max}(n)$ for $n = 8\dots 12$)

| $n$ | $\|L(n)\|$ | $D_4$ orbits | Valid `1:1` | Valid `1:2` | $F_{\max}(n)$ (exact) | Barrier $2n^2-(n-F_{\max})$ | Best Published $a(n)\le$ | Sharpness heights | Min. pats |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 8 | 380 | 57 | 0 | 4,834 | **4** | **124** | 118 (Lee) / 116 (ArtificialZeng) | `[0,1,3,4]` | 1 |
| 9 | 368 | 51 | 0 | 3,596 | **4** | **157** | 153 (hogaku) / 149 (ArtificialZeng) | `[0,1,3,4]` | 3 |
| 10 | 1,135 | 156 | 32 | 26,242 | **5** | **195** | 190 (ArtificialZeng, hogaku) | `[0,1,2,7,8]` | 11 |
| 11 | 1,120 | 158 | 24 | 23,320 | **5** | **236** | 231 (ArtificialZeng, hogaku) | `[0,1,3,8,10]` | 16 |
| 12 | 4,348 | 566 | 26 | 456,046 | **5** | **281** | 276 (hogaku) | `[0,1,2,7,11]` | 42 |

Explicit minimized forbidden patterns (73 total) and sharpness-witness coordinates are stored in `upper_bounds/ub_report_n{8..12}.json` and reproduced verbatim in `paper/main.tex` Appendix A.

---

## 3. Verified Reference Lower-Bound Witnesses (`n = 6..16`)
Symmetry-stratified CP-SAT/LNS witnesses (`witnesses/a399138_n{6..16}.json`, 14,211,004 triples checked, 0 collinear) are included as reference constructions, **not** current records:

| $n$ | Our $M$ | $M/n^2$ | $\|Stab(S)\|$ | Best Published (Dec 2026) | Triples checked |
|---:|---:|---:|---:|---|---:|
| 12 | 192 | 1.333 | 12 | 194 (Shankar) | 1,161,280 |
| 13 | 212 | 1.254 | 24 | 222 (Shankar) | 1,565,620 |
| 14 | 244 | 1.245 | 24 | 248 (Rasmussen) | 2,391,444 |
| 15 | 268 | 1.191 | 24 | 284 (Rasmussen) | 3,172,316 |
| 16 | 296 | 1.156 | 24 | 312 (Rasmussen) | 4,278,680 |

---

## 4. Verification Chain & Lean 4.37.1 Formalization
1. **Completeness of $L(n)$**: `certify_2d_completeness.py` (portable `--kissat`) is included so users with Kissat can reproduce the `n = 8, 9, 10` SAT UNSAT proofs recorded in `upper_bounds/completeness_cert.json` (`verify_upper_bounds.py` reads the JSON summary rather than re-running Kissat or DRAT logs). Independent column-axis enumerator `indep_enum_col_2d.cpp` (dynamic `std::gcd` integer ray-stepping, no precomputed line-mask table, exhaustive 2D cross-product post-check) runs live in CI for `n = 8, 9, 10` and optionally matches `L(11), L(12)` 1-to-1 and OEIS `A000755`/`A000769`.
2. **Forbidden patterns + positive controls**: `verify_ub_patterns.cpp` (no $D_4$ symmetry reduction) confirms all 73 forbidden patterns return 0 solutions and all 5 sharpness height sets are feasible.
3. **Subset exclusion & witnesses**: `verify_upper_bounds.py` checks 2D layer validity, $D_4$ orbits, pattern monotonicity, all $2^n$ height subsets, exact per-height $z$-layer occupancy of all 5 sharpness witnesses, and negative controls. `verify_all.py` checks all 11 reference witnesses.
4. **Lean 4.37.1 (`lean/`, no Mathlib, zero `sorry`)**: `Defs.lean` and `SubsetCover.lean` use pure standard axioms only (`[propext, Classical.choice, Quot.sound]`). `PatternsN8N9.lean` proves `a8_le_124_from_L8` and `a9_le_157_from_L9` conditionally on `CompleteFullLayers` (external, unlike Usta/hogaku's internal coverage proofs) using `native_decide` on finite layer loops. `Witnesses.lean` uses kernel `decide` for length, `fullHeights`, grid bounds, and strict ordering, and `native_decide` only on the $O(k^2 \log k)$ pairwise direction check. Every theorem is audited in `Audit.lean`.

## 5. Provenance
Developed with AI assistance (Antigravity / Gemini coding agent) under human direction; every claim reduces to standalone exact-integer verifiers and Lean 4 proofs. See `PROVENANCE.md`.

## References
1. OEIS Foundation, *A399138* (`https://oeis.org/A399138`), *A000755*, *A000769*.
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
