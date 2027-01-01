# OEIS A399138 — Exact Full-Layer Packing Numbers `F_max(8..12) = 4, 4, 5, 5, 5`, Single-Axis Exclusion Barrier & Reference Witnesses (`v1.1.0`)

[![Zero-Trust Verification](https://github.com/ginkos-01/a399138-dual-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/ginkos-01/a399138-dual-bounds/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25763835.svg)](https://doi.org/10.5281/zenodo.25763835)

**Author:** KWOK Chun (郭鎮, Ginkos) · **Version:** `v1.1.0` (January 2027) · **Zenodo DOI (`v1.0.1` archive):** https://doi.org/10.5281/zenodo.25763835

> **Revision Note (`v1.1.0`, Jan 1, 2027):** An adversarial GitHub prior-art audit identified public December 12–26, 2026 repositories that establish tighter upper bounds on $a(n)$ (`Lee`, `ArtificialZeng`, `hogaku`) and larger lower-bound witnesses for $n = 12\dots 16$ (`Shankar`, `Rasmussen`) than the bounds reported in `v1.0.0`/`v1.0.1`. Release `v1.1.0` corrects all prior-art attributions, **does not claim record status** for any superseded $a(n)$ bound or witness, reframes the main result accurately around the **exact single-axis full-layer packing numbers** $F_{\max}(8\dots 12) = 4, 4, 5, 5, 5$ and the resulting structural exclusion barrier, and hardens the verifiers, completeness certifier, CI checks, and Lean 4 audit.

## Problem Definition
**OEIS A399138**: $a(n)$ is the maximum size of a subset $S \subseteq \{0, \dots, n-1\}^3$ containing no three collinear points in $\mathbb{R}^3$ (equivalently, $(p_2 - p_1) \times (p_3 - p_1) \neq (0, 0, 0)$ in exact integer arithmetic for all distinct triples $p_1, p_2, p_3 \in S$).

Exact values (`arXiv:2609.25133` & OEIS `A399138`): $a(1), \dots, a(6) = 1, 8, 16, 28, 40, 64$.

## Main Result: Exact Single-Axis Full-Layer Packing Numbers & Barrier (`n = 8..12`)
A horizontal layer $\{z = c\} \cap [n]^3$ contains at most $2n$ points (two per row). Let $F_{\max}(n)$ be the maximum number of full ($2n$-point) parallel layers that can coexist without three collinear points across **arbitrary** (not necessarily equidistant) height subsets $H \subseteq \{0, \dots, n-1\}$. Then:
$$a(n) \le 2n^2 - (n - F_{\max}(n)).$$

Every $F_{\max}(n)$ below is **exact** (all size-$(F_{\max}+1)$ height subsets are excluded via 73 minimal forbidden patterns, AND an explicit $F_{\max}$-layer sharpness witness is verified with 0 collinear triples). Consequently, these ceilings represent the **sharp mathematical barrier of single-axis full-layer exclusion alone** — tighter bounds on $a(n)$ *necessarily* require multi-axis full-section coupling and/or near-full $(2n-1)$-point layer analysis.

| `n` | `\|L(n)\|` (`A000755`) | `D4` (`A000769`) | Completeness Cert | Exact `F_max(n)` | Single-Axis Full-Layer Ceiling | Best Published `a(n) <=` (Dec 2026) | Min. Pats | Sharpness Heights |
|---:|---:|---:|---|---:|---:|---|---:|---|
| 8 | 380 | 57 | Kissat UNSAT + CI col-enum | **4** | **124** | `118` (Lee, Dec 12) / `116` (ArtificialZeng r015, Dec 22) | 1 | `[0, 1, 3, 4]` |
| 9 | 368 | 51 | Kissat UNSAT + CI col-enum | **4** | **157** *(vs. Usta 158)* | `153` (hogaku, Dec 26) / `149` (ArtificialZeng r016, Dec 22) | 3 | `[0, 1, 3, 4]` |
| 10 | 1,135 | 156 | Kissat 45-shard + CI col-enum | **5** | **195** *(vs. Usta 198)* | `190` (ArtificialZeng r016, Dec 22; hogaku, Dec 26) | 11 | `[0, 1, 2, 7, 8]` |
| 11 | 1,120 | 158 | Col-axis enum (`33.2s`) | **5** | **236** *(vs. Usta 239)* | `231` (ArtificialZeng r016, Dec 22; hogaku, Dec 26) | 16 | `[0, 1, 3, 8, 10]` |
| 12 | 4,348 | 566 | Col-axis enum (`315.0s`) | **5** | **281** *(vs. `2n^2=288`)* | `276` (hogaku, Lean 4.24.0 + dual C++20, Dec 26) | 42 | `[0, 1, 2, 7, 11]` |

*(For `n = 7`: published upper bounds progressed from `97` by Withers and `90` by Kudriashov to `88` by Lee [Dec 12], `86` reported by ArtificialZeng r015 [Dec 22], and `80` by Brian Yu [Byeonghoon Yu, `hexagon:2612.09183v1`, Zenodo `10.5281/zenodo.25471019`, Dec 21/27, 2026].)*

## Verified Reference Lower-Bound Witnesses (`n = 6..16`)
These symmetry-stratified CP-SAT/LNS configurations are included as independently verified **reference witnesses — not current world records**. Prior published lower bounds through Dec 2026:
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

# 3. All 2D layer files, D4 orbits, pattern monotonicity, 2^n exclusions, exact z-layer counts & negative tests
python3 verify_upper_bounds.py

# 4. Independent NO-symmetry C++20 re-verification of all 73 forbidden patterns + 5 sharpness positive controls
g++ -O3 -std=c++20 -fopenmp verify_ub_patterns.cpp -o /tmp/verify_ub_patterns
/tmp/verify_ub_patterns ./upper_bounds

# 5. Live independent column-axis 2D layer completeness check (n=8..10 run in CI; n=11,12 optional)
g++ -O3 -std=c++20 -fopenmp indep_enum_col_2d.cpp -o /tmp/indep_enum_col_2d
/tmp/indep_enum_col_2d 8 ./upper_bounds/layers_n8.txt
/tmp/indep_enum_col_2d 9 ./upper_bounds/layers_n9.txt
/tmp/indep_enum_col_2d 10 ./upper_bounds/layers_n10.txt
# Optional (~33s and ~315s on 4 cores):
/tmp/indep_enum_col_2d 11 ./upper_bounds/layers_n11.txt
/tmp/indep_enum_col_2d 12 ./upper_bounds/layers_n12.txt

# 6. Zero-dependency Lean 4.37.1 formalization & complete axiom audit (0 sorry, 0 Mathlib)
(cd lean && lake build)

# 7. Optional: reproduce Kissat SAT UNSAT completeness certificates (requires kissat binary)
python3 certify_2d_completeness.py --ns 8,9,10 --kissat /path/to/kissat --out /tmp/completeness_cert.json
```

*(Note on zero-trust scope: `verify_upper_bounds.py` checks the recorded JSON summary `upper_bounds/completeness_cert.json` rather than re-running Kissat or verifying DRAT/LRAT proof logs. GitHub Actions CI therefore also runs `indep_enum_col_2d.cpp` live for `n = 8, 9, 10`, and `certify_2d_completeness.py` is bundled in the repository root for independent Kissat replay.)*

## Lean 4.37.1 Formalization (`lean/`, Zero Mathlib, Zero `sorry`)
`lean/` provides a self-contained Lean 4.37.1 (`leanprover/lean4:v4.37.1`) formalization with **every theorem** audited by `A399138/Audit.lean` (`#print axioms`, 0 `sorryAx`):

| Module | Main Theorems | Axioms Used (Lean 4.37.1) | External Assumption |
|---|---|---|---|
| `A399138/Defs.lean` | `lemma1_upper_bound`, `lemma2_collinear_iff_ratio`, `lemma2_affine_image_forbidden`, `noThreeInLine_of_checks` | `[propext, Classical.choice, Quot.sound]` only | None |
| `A399138/SubsetCover.lean` | `ub_n8` (`<=124`), `ub_n9` (`<=157`), `ub_n10` (`<=195`), `ub_n11` (`<=236`), `ub_n12` (`<=281`) | `[propext, Classical.choice, Quot.sound]` only (pure kernel `decide`) | Forbidden pattern list `pats{n}` |
| `A399138/PatternsN8N9.lean` | `a8_le_124_from_L8`, `a9_le_157_from_L9`, `existsPat0134_n9_pos_control` | Standard axioms + `._native.native_decide.ax_*` (bit-mask soundness is pure standard axioms) | `CompleteFullLayers` for `L(8), L(9)` (external) |
| `A399138/Witnesses.lean` | `witness6..16_len/_valid`, `sharp8..12_len/_fullHeights/_valid` | `_len`, `_fullHeights`, grid bounds & ordering: kernel `decide`; `_valid` pairwise direction check: standard + `._native.native_decide.ax_*` | None |

*(Comparison with peers: Usta [`umitkaanusta/no-three-in-cube`] and hogaku [`hogaku/no-three-in-line-3d`] formalize internal 2D layer-enumeration coverage directly inside Lean — removing the external `CompleteFullLayers` hypothesis — and Usta checks witness lists with pure kernel `decide +kernel`.)*

## Repository Contents
- `paper/`: Updated LaTeX preprint (`main.tex`) and compiled PDF (`a399138_preprint.pdf`).
- `lean/`: Zero-dependency Lean 4.37.1 formalization (`Defs.lean`, `SubsetCover.lean`, `Witnesses.lean`, `PatternsN8N9.lean`, `Audit.lean`).
- `witnesses/a399138_n{6..16}.json`: Canonical sorted-coordinate reference witnesses.
- `upper_bounds/layers_n{8..12}.txt`: Exhaustive lists of all `2n`-point 2D NTIL configurations (`A000755`).
- `upper_bounds/ub_report_n{8..12}.json`: Minimized forbidden pattern certificates and exact sharpness witnesses.
- `upper_bounds/completeness_cert.json`: Recorded Kissat SAT UNSAT (`n = 8..10`) and column-axis enumeration (`n = 11, 12`) certificates.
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
