# OEIS A399138 — First Nontrivial Upper Bound `a(13) <= 325` & Exact Single-Axis Barrier `F_max(8..13) = 4, 4, 5, 5, 5, 6` (`v2.0.0`)

[![Zero-Trust Verification](https://github.com/ginkos-01/a399138-dual-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/ginkos-01/a399138-dual-bounds/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25763835.svg)](https://doi.org/10.5281/zenodo.25763835)

**Author:** KWOK Chun (郭鎮, Ginkos) · **Version:** `v2.0.0` (January 2, 2027) · **Prior Zenodo DOI (`v1.0.1` archive):** https://doi.org/10.5281/zenodo.25763835

> **Headline (`v2.0.0`, Jan 2, 2027):** Release `v2.0.0` establishes two verified mathematical results for `OEIS A399138` using zero-floating-point exact-integer computation, independent cross-audits, and a zero-dependency Lean 4.37.1 formalization:
> 1. **Theorem 1 — First nontrivial upper bound for `n = 13`: `a(13) <= 325`** (13 below the trivial `2 * 13^2 = 338` and 6 below the exact single-axis barrier `331`), proved across all **84/84** reduced height triples with **0 unresolved triples** and zero symmetry assumptions on `S`.
> 2. **Theorem 2 — Exact single-axis full-layer packing numbers & barrier: `F_max(8..13) = 4, 4, 5, 5, 5, 6`** (exact single-axis ceilings `124, 157, 195, 236, 281, 331`), backed by **87** minimized forbidden patterns and **6** verified sharpness witnesses.
>
> **Prior-art honesty:** Superseded bounds for `n = 8..12` and reference lower-bound witnesses for `n = 12..16` are **not** claimed as world records; published December 2026 records by Lee, Usta, Shankar, Brian Yu, ArtificialZeng, Rasmussen, and hogaku are explicitly credited below.

## Problem Definition
**OEIS A399138**: $a(n)$ is the maximum size of a subset $S \subseteq \{0, \dots, n-1\}^3$ containing no three collinear points in $\mathbb{R}^3$ (equivalently, $(p_2 - p_1) \times (p_3 - p_1) \neq (0, 0, 0)$ in exact integer arithmetic for all distinct triples $p_1, p_2, p_3 \in S$).

Exact values (`arXiv:2609.25133` & OEIS `A399138`): $a(1), \dots, a(6) = 1, 8, 16, 28, 40, 64$.

## Theorem 1: First Nontrivial Upper Bound `a(13) <= 325`
Suppose $|S| \ge 326 = 13 \cdot 25 + 1 = n(2n - 1) + 1$ in $\{0, \dots, 12\}^3$. By the pigeonhole principle, each coordinate axis ($x, y, z$) admits at least one full ($26$-point) slice. Applying cube symmetry $B_3$ maps one full slice on each axis to heights $(b_x, b_y, b_z)$ with $0 \le b_x \le b_y \le b_z \le 6$, yielding $\binom{6+3}{3} = 84$ reduced height triples.

For every triple $(L_x, L_y, L_z) \in L(13)^3$ compatible on the three intersection lines (`|L(13)| = 3,622`), `three_axis_ub.cpp` computes the exact per-slice residual upper bound (`<= 26`, `<= 25`, `<= 24` via exact-integer `NearFullSolver`) along all three axes, applies stabilizer reduction $\mathrm{Stab}_{B_3}(b_x, b_y, b_z)$ (verified orders `6, 4, 48`), and performs sound `L_far` two-branch splits on remaining `24`-point-budget slices. Across all **84/84** height triples (`1,054.988s` on 4 threads, logs in `upper_bounds/three_axis_logs/`), every valid triple is rejected on at least one axis with **0 unresolved triples**:

| Chunk (height triples) | Matched | Sym. skipped | Valid | Prune `x` | Prune `y` | Prune `z` | `L_far` inst. | Unres. | Time (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `[1..1]` `(0,0,0)` | 520,095 | 346,585 | 173,510 | 65,188 | 44,779 | 63,543 | 766 / 372,297 | 0 | 429.061 |
| `[2..15]` | 2,532,612 | 438,158 | 437,882 | 127,060 | 123,870 | 186,952 | 6,187 / 282,366 | 0 | 508.411 |
| `[16..84]` | 19,417,694 | 9,451,361 | 394,902 | 179,605 | 116,101 | 99,196 | 2,672 / 52,386 | 0 | 117.516 |
| **Total (84/84)** | **22,470,401** | **10,236,104** | **1,006,294** | **371,853** | **284,750** | **349,691** | **9,625 / 707,049** | **0** | **1,054.988** |

Sanity benchmarks with the identical binary reproduce `a(9) <= 153` (`0.868s`), `a(10) <= 190` (`5.243s`), and `a(11) <= 231` (`6.615s`), all with `0` unresolved triples.

## Theorem 2: Exact Single-Axis Full-Layer Packing Numbers & Barrier (`n = 8..13`)
A horizontal layer $\{z = c\} \cap [n]^3$ contains at most $2n$ points (two per row). Let $F_{\max}(n)$ be the maximum number of full ($2n$-point) parallel layers that can coexist without three collinear points across **arbitrary** (not necessarily equidistant) height subsets $H \subseteq \{0, \dots, n-1\}$. Then:
$$a(n) \le 2n^2 - (n - F_{\max}(n)).$$

Every $F_{\max}(n)$ below is **exact** (all size-$(F_{\max}+1)$ height subsets are excluded via **87** minimal forbidden patterns, AND an explicit $F_{\max}$-layer sharpness witness is verified with 0 collinear triples). Consequently, these ceilings represent the **sharp mathematical barrier of single-axis full-layer exclusion alone**; Theorem 1 breaks the `n = 13` ceiling (`331`) by **6 points** via three-axis coupling and near-full slice analysis.

| `n` | `\|L(n)\|` (`A000755`) | `D4` (`A000769`) | Completeness Cert | Exact `F_max(n)` | Single-Axis Ceiling | Best Published / Proved `a(n) <=` | Min. Pats | Sharpness Heights |
|---:|---:|---:|---|---:|---:|---|---:|---|
| 8 | 380 | 57 | Kissat UNSAT + CI col-enum | **4** | **124** | `118` (Lee) / `116` (ArtificialZeng r015) | 1 | `[0, 1, 3, 4]` |
| 9 | 368 | 51 | Kissat UNSAT + CI col-enum | **4** | **157** *(vs. Usta 158)* | `153` (hogaku) / `149` (ArtificialZeng r016) | 3 | `[0, 1, 3, 4]` |
| 10 | 1,135 | 156 | Kissat 45-shard + CI col-enum | **5** | **195** *(vs. Usta 198)* | `190` (ArtificialZeng r016, hogaku) | 11 | `[0, 1, 2, 7, 8]` |
| 11 | 1,120 | 158 | Col-enum (`ColMask` `9.13s`, CI) | **5** | **236** *(vs. Usta 239)* | `231` (ArtificialZeng r016, hogaku) | 16 | `[0, 1, 3, 8, 10]` |
| 12 | 4,348 | 566 | Col-enum (`ColMask` `109.28s`) | **5** | **281** *(vs. `2n^2=288`)* | `276` (hogaku, Lean 4.24.0 + dual C++20) | 42 | `[0, 1, 2, 7, 11]` |
| 13 | 3,622 | 499 | Col-enum (4 shards, `1,023.915s`) | **6** | **331** *(vs. `2n^2=338`)* | **`325` (Theorem 1, this work)** | 14 | `[0, 1, 3, 8, 10, 11]` |

*(For `n = 7`: published upper bounds progressed from `97` by Withers and `90` by Kudriashov to `88` by Lee [Dec 12], `86` reported by ArtificialZeng r015 [Dec 22], and `80` by Brian Yu [Byeonghoon Yu, `hexagon:2612.09183v1`, Zenodo `10.5281/zenodo.25471019`, Dec 21/27, 2026].)*

## Verified Reference Lower-Bound Witnesses (`n = 6..16`)
These symmetry-stratified CP-SAT/LNS configurations are included as independently verified **reference witnesses — not current world records** for `n = 12..16`. Prior published lower bounds through Dec 2026:
- `n = 7`: `74` (Z. Zhuang, Dec 2, 2026, OEIS `A399138`; N. Nishida, `arXiv:2612.00585`, Prop. 5 & Appendix A).
- `n = 8, 10, 11`: `94, 138, 164` (A. Kudriashov, `arXiv:2609.25133`).
- `n = 9`: `117` (U. K. Usta, `hexagon:2612.03406v1`, Dec 17, 2026).
- `n = 12, 13`: `194, 222` (R. Shankar, `github.com/RyGuy108/conjecture-lab`, Dec 21, 2026; note also Kudriashov's prime bound `a(13) >= 169` from Prop. 3.1, and R. Chen's Dec 20 pending OEIS draft `a(12) >= 179`).
- `n = 14, 15, 16`: `248, 284, 312` (K.-M. Rasmussen, `github.com/knutimon/no-three-in-line-cubes`, Dec 22, 2026; Shankar Dec 21 had `242, 266, 296`).

| `n` | Our `M` | `M / n^2` | `\|Stab(S)\|` | Status vs Published (Dec 2026) | Triples Checked | Collinear | Axis Layer Profile (`x = y = z` when symmetric) |
|---:|---:|---:|---:|---|---:|---:|---|
| 6 | **64** | 1.778 | 24 | Optimum (`a(6) = 64`) | 41,664 | 0 | `[12, 10, 10, 10, 10, 12]` |
| 7 | **73** | 1.490 | 6 | 1 below `74` (Zhuang / Nishida) | 62,196 | 0 | `[13, 12, 9, 10, 9, 10, 10]` |
| 8 | **94** | 1.469 | 1 | Ties `94` (Kudriashov; asym.) | 134,044 | 0 | `x=[12,13,11,9,11,12,14,12]`, `y=[14,12,12,10,8,12,14,12]`, `z=[12,13,12,11,9,12,13,12]` |
| 9 | **116** | 1.432 | 12 | 1 below `117` (Usta; `class=27` opt.) | 253,460 | 0 | `[14, 14, 12, 14, 8, 14, 12, 14, 14]` |
| 10 | **138** | 1.380 | 12 | Ties `138` (Kudriashov; `class=27`) | 428,536 | 0 | `[17, 16, 15, 11, 10, 10, 11, 15, 16, 17]` |
| 11 | **164** | 1.355 | 12 | Ties `164` (Kudriashov; `class=27`) | 721,764 | 0 | `[18, 19, 16, 12, 11, 12, 11, 12, 16, 19, 18]` |
| 12 | **192** | 1.333 | 12 | 2 below `194` (Shankar; ref. witness) | 1,161,280 | 0 | `[19, 20, 14, 15, 13, 15, 15, 13, 15, 14, 20, 19]` |
| 13 | **212** | 1.254 | 24 | 10 below `222` (Shankar; ref. witness) | 1,565,620 | 0 | `[18, 20, 16, 16, 16, 18, 4, 18, 16, 16, 16, 20, 18]` |
| 14 | **244** | 1.245 | 24 | 4 below `248` (Rasmussen; ref. witness) | 2,391,444 | 0 | `[22, 20, 26, 12, 18, 18, 6, 6, 18, 18, 12, 26, 20, 22]` |
| 15 | **268** | 1.191 | 24 | 16 below `284` (Rasmussen; ref. witness) | 3,172,316 | 0 | `[26, 20, 24, 22, 10, 14, 14, 8, 14, 14, 10, 22, 24, 20, 26]` |
| 16 | **296** | 1.156 | 24 | 16 below `312` (Rasmussen; ties Shankar) | 4,278,680 | 0 | `[22, 24, 14, 22, 18, 14, 16, 18, 18, 16, 14, 18, 22, 14, 24, 22]` |

Total triples exhaustively verified: **14,211,004** (0 collinear).

## Verification Commands
```bash
# 1. File integrity
sha256sum -c SHA256SUMS.txt

# 2. All reference lower-bound witnesses (Python 3 stdlib only, zero floating-point ops)
python3 verify_all.py

# 3. All 2D layer files (n=8..13), D4 orbits, pattern monotonicity, 2^n exclusions & sharpness controls
python3 verify_upper_bounds.py

# 4. Independent NO-symmetry C++20 re-verification of all 87 forbidden patterns + 6 sharpness positive controls
g++ -O3 -std=c++20 -fopenmp verify_ub_patterns.cpp -o /tmp/verify_ub_patterns
/tmp/verify_ub_patterns ./upper_bounds

# 5. Live independent ColMask column-axis 2D layer completeness check (n=8..11 run in CI; n=12,13 optional)
g++ -O3 -std=c++20 -Wall -Wextra -fopenmp -march=native indep_enum_col_2d.cpp -o /tmp/indep_enum_col_2d
/tmp/indep_enum_col_2d 8 ./upper_bounds/layers_n8.txt
/tmp/indep_enum_col_2d 9 ./upper_bounds/layers_n9.txt
/tmp/indep_enum_col_2d 10 ./upper_bounds/layers_n10.txt
/tmp/indep_enum_col_2d 11 ./upper_bounds/layers_n11.txt
# Optional (~109s for n=12; ~1,024s across 4 col-0 shards for n=13 on 4 cores):
/tmp/indep_enum_col_2d 12 ./upper_bounds/layers_n12.txt
/tmp/indep_enum_col_2d 13 ./upper_bounds/layers_n13.txt

# 6. Unified three-axis solver: selftest, n=9..11 sanity proofs, n=13 full proof & ablations
g++ -O3 -std=c++20 -Wall -Wextra -fopenmp -march=native three_axis_ub.cpp -o /tmp/three_axis_ub
/tmp/three_axis_ub --selftest
/tmp/three_axis_ub --n 9 --layers ./upper_bounds/layers_n9.txt
/tmp/three_axis_ub --n 10 --layers ./upper_bounds/layers_n10.txt
/tmp/three_axis_ub --n 11 --layers ./upper_bounds/layers_n11.txt
/tmp/three_axis_ub --n 13 --layers ./upper_bounds/layers_n13.txt
/tmp/three_axis_ub --n 13 --layers ./upper_bounds/layers_n13.txt --start-idx 80 --end-idx 84 --no-stab --no-lfar
/tmp/three_axis_ub --n 13 --layers ./upper_bounds/layers_n13.txt --start-idx 14 --end-idx 28 --no-lfar

# 7. Independent Kissat + brute-force 3D cross-audit (requires kissat binary)
python3 audit_three_axis_kissat.py --kissat /path/to/kissat

# 8. Zero-dependency Lean 4.37.1 formalization & complete axiom audit (0 sorry, 0 Mathlib)
(cd lean && lake build && lake env lean A399138/Audit.lean)

# 9. Optional: reproduce Kissat SAT UNSAT completeness certificates for n=8..10
python3 certify_2d_completeness.py --ns 8,9,10 --kissat /path/to/kissat --out /tmp/completeness_cert.json
```

*(Note on zero-trust scope: `verify_upper_bounds.py` checks the recorded JSON summary `upper_bounds/completeness_cert.json` rather than re-running Kissat or DRAT/LRAT logs. GitHub Actions CI therefore runs `indep_enum_col_2d.cpp` live for `n = 8..11`, `verify_ub_patterns.cpp` for all 87 patterns + 6 controls, and `three_axis_ub.cpp` for `--selftest`, full `n = 9..11`, and `n = 13` boundary/ablation ranges `[75..84]` and `[80..84] --no-stab --no-lfar`.)*

## Lean 4.37.1 Formalization (`lean/`, Zero Mathlib, Zero `sorry`)
`lean/` provides a self-contained Lean 4.37.1 (`leanprover/lean4:v4.37.1`) formalization with **0 errors, 0 warnings, 0 `sorry`, and 0 `sorryAx`**, audited in full by `A399138/Audit.lean` (`#print axioms`). All **16** core, subset-covering (`ub_n8..ub_n13`), and three-axis reduction theorems depend **only** on standard axioms `[propext, Classical.choice, Quot.sound]`:

| Module | Main Theorems | Axioms Used (Lean 4.37.1) | External Assumption |
|---|---|---|---|
| `A399138/Defs.lean` | `lemma1_upper_bound`, `lemma2_collinear_iff_ratio`, `lemma2_affine_image_forbidden`, `noThreeInLine_of_checks` | `[propext, Classical.choice, Quot.sound]` only | None |
| `A399138/SubsetCover.lean` | `ub_n8` (`<=124`), `ub_n9` (`<=157`), `ub_n10` (`<=195`), `ub_n11` (`<=236`), `ub_n12` (`<=281`), `ub_n13` (`<=331`) | `[propext, Classical.choice, Quot.sound]` only (pure kernel `decide`) | Forbidden pattern list `pats{n}` |
| `A399138/ThreeAxis.lean` | `b3_isometry_preserves_NoThreeInLine`, `exists_full_slices_of_gt_n_2n_minus_1`, `centrality_reduction`, `directional_capacity_bound`, `directional_reject_of_excess`, `lfar_case_split_sound`, `projection_sound_3d` | `[propext, Classical.choice, Quot.sound]` only (zero `native_decide`) | None |
| `A399138/PatternsN8N9.lean` | `a8_le_124_from_L8`, `a9_le_157_from_L9`, `existsPat0134_n9_pos_control` | Standard axioms + `._native.native_decide.ax_*` (bit-mask soundness is pure standard axioms) | `CompleteFullLayers` for `L(8), L(9)` |
| `A399138/Witnesses.lean` | `witness6..16_len/_valid`, `sharp8..13_len/_fullHeights/_valid` | `_len`, `_fullHeights`, grid bounds & ordering: kernel `decide`; pairwise check: `native_decide` | None |

*(Honest trust-boundary comparison: Unlike Usta [`umitkaanusta/no-three-in-cube`] and hogaku [`hogaku/no-three-in-line-3d`], which formalize internal 2D enumeration coverage and finite search inside Lean itself, this repository proves all mathematical reduction theorems in pure-kernel Lean 4.37.1 while cross-auditing the finite `n = 13` search in `three_axis_ub.cpp` externally via `indep_enum_col_2d.cpp`, `verify_ub_patterns.cpp`, live ablations, and `audit_three_axis_kissat.py`.)*

## Repository Contents
- `paper/`: Updated LaTeX preprint (`main.tex`) and compiled 8-page PDF (`a399138_preprint.pdf`).
- `lean/`: Zero-dependency Lean 4.37.1 formalization (`Defs.lean`, `SubsetCover.lean`, `ThreeAxis.lean`, `PatternsN8N9.lean`, `Witnesses.lean`, `Audit.lean`).
- `three_axis_ub.cpp`: Unified exact-integer three-axis coupling + near-full slice solver (`a(9)<=153`, `a(10)<=190`, `a(11)<=231`, `a(13)<=325`).
- `audit_three_axis_kissat.py`: Independent Kissat + brute-force 3D cross-auditor (zero shared code with `three_axis_ub.cpp`).
- `witnesses/a399138_n{6..16}.json`: Canonical sorted-coordinate reference witnesses.
- `upper_bounds/layers_n{8..13}.txt`: Exhaustive lists of all `2n`-point 2D NTIL configurations (`A000755`).
- `upper_bounds/ub_report_n{8..13}.json`: Minimized forbidden pattern certificates (87 total) and 6 exact sharpness witnesses.
- `upper_bounds/completeness_cert.json`: Recorded Kissat SAT UNSAT (`n = 8..10`) and column-axis enumeration (`n = 11..13`) certificates.
- `upper_bounds/three_axis_logs/`: Complete `three_axis_ub.cpp` proof logs for `n = 9, 10, 11` and all `84/84` `n = 13` height triples.
- `upper_bounds/three_axis_audit_n13.json`: Independent Kissat + brute-force audit report for `n = 13`.
- `certify_2d_completeness.py`: Portable Kissat CNF completeness certifier (`--kissat`).
- `verify_all.py`, `verify_upper_bounds.py`, `verify_ub_patterns.cpp`, `indep_enum_col_2d.cpp`: Standalone exact-integer verifiers.
- `PROVENANCE.md`, `PAPER_DRAFT.md`, `OEIS_SUBMISSION_DRAFT.txt`, `CITATION.cff`, `LICENSE`, `SHA256SUMS.txt`.

## Prior Art & References
- A. Pór and D. R. Wood, *No-three-in-line-in-3D*, Algorithmica **47** (2007), 481–488.
- A. Kudriashov, `arXiv:2609.25133` (Sep 2026); `github.com/iwasborninbali/oeis-A399138`.
- E. Withers, $a(7) \le 97$ (Nov 2026, cited on OEIS `A399138`).
- Z. Zhuang (Dec 2, 2026, OEIS `A399138`) and N. Nishida, `arXiv:2612.00585` (Dec 2026, Prop. 5 & Appendix A): $a(7) \ge 74$.
- J. Lee (Lee Jaewoo), `github.com/jaewoolee013/A399138-upper-bounds` (Dec 12, 2026): $a(7) \le 88$, $a(8) \le 118$.
- U. K. Usta, `hexagon:2612.03406v1`, `github.com/umitkaanusta/no-three-in-cube` (Dec 17, 2026): $a(9) \ge 117$; $a(9)\le 158, a(10)\le 198, a(11)\le 239$.
- R. Shankar, `github.com/RyGuy108/conjecture-lab` (Dec 21, 2026): $a(12)\ge 194, a(13)\ge 222, a(14)\ge 242, a(15)\ge 266, a(16)\ge 296$ (note also R. Chen's Dec 20 pending OEIS draft $a(12)\ge 179$).
- B. Yu (Byeonghoon / Brian Yu), `hexagon:2612.09183v1`, Zenodo `10.5281/zenodo.25471019` (Dec 21/27, 2026): $a(7) \le 80$.
- ArtificialZeng, `github.com/ArtificialZeng/AI-Has-Taste` records 015–016 (Dec 22, 2026): reported $a(7)\le 86, a(8)\le 116, a(9)\le 149, a(10)\le 190, a(11)\le 231$.
- K.-M. Rasmussen, `github.com/knutimon/no-three-in-line-cubes` (Dec 22, 2026): $a(14)\ge 248, a(15)\ge 284, a(16)\ge 312$ (through $n = 24$).
- hogaku, `github.com/hogaku/no-three-in-line-3d`, Zenodo `10.5281/zenodo.25668039` (Dec 26, 2026): Lean 4.24.0 + dual C++20 proof of $a(12) \le 276$, C++20 logs for $a(9)\le 153, a(10)\le 190, a(11)\le 231$, and single-plane LP barrier at 276.
