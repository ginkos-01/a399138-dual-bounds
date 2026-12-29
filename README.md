# OEIS A399138 — Dual-Bounded Zero-Trust Release (`n = 6..16` Lower Bounds, `n = 8..12` Exact Planar-Layer Upper Bounds)

[![Zero-Trust Verification](https://github.com/ginkos-01/a399138-dual-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/ginkos-01/a399138-dual-bounds/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25763835.svg)](https://doi.org/10.5281/zenodo.25763835)

**Author:** KWOK Chun (郭鎮, Ginkos) · **DOI:** https://doi.org/10.5281/zenodo.25763835

## Problem Definition
**OEIS A399138**: $a(n)$ is the maximum size of a subset $S \subseteq \{0, \dots, n-1\}^3$ containing no three collinear points in $\mathbb{R}^3$ (equivalently, $(p_2 - p_1) \times (p_3 - p_1) \neq (0, 0, 0)$ in exact integer arithmetic for all distinct triples $p_1, p_2, p_3 \in S$).

Known exact values (`arXiv:2609.25133` & OEIS `A399138`): $a(1), \dots, a(6) = 1, 8, 16, 28, 40, 64$.

## Summary of Certified Upper Bounds (`n = 8..12`)
A horizontal layer $\{z = c\} \cap [n]^3$ contains at most $2n$ points (two per row). Let $F_{\max}(n)$ be the maximum number of full ($2n$-point) parallel layers that can coexist without three collinear points across **arbitrary** (not necessarily equidistant) height subsets $H \subseteq \{0, \dots, n-1\}$. Then:
$$a(n) \le 2n^2 - (n - F_{\max}(n)).$$

Every $F_{\max}(n)$ below is **exact** (both all size-$(F_{\max}+1)$ height subsets are excluded and an explicit $F_{\max}$-layer sharpness witness is verified with 0 collinear triples):

| `n` | `\|L(n)\|` (`A000755`) | `D4` (`A000769`) | Completeness Cert | Exact `F_max(n)` | Certified Upper Bound `a(n) <=` | Prior Published Upper Bound | Trivial `2n^2` | Min. Forbidden Pats | Sharpness Heights |
|---:|---:|---:|---|---:|---:|---|---:|---:|---|
| 8 | 380 | 57 | Kissat UNSAT (`2.6s`) | **4** | **124** | — | 128 | 1 | `[0, 1, 3, 4]` |
| 9 | 368 | 51 | Kissat UNSAT (`26.1s`) | **4** | **157** | `158` (Usta, `hexagon:2612.03406v1`) | 162 | 3 | `[0, 1, 3, 4]` |
| 10 | 1,135 | 156 | Kissat 45-shard UNSAT (`184.5s`) | **5** | **195** | `198` (Usta, `hexagon:2612.03406v1`) | 200 | 11 | `[0, 1, 2, 7, 8]` |
| 11 | 1,120 | 158 | Col-axis enum (`33.2s`) | **5** | **236** | `239` (Usta, `hexagon:2612.03406v1`) | 242 | 16 | `[0, 1, 3, 8, 10]` |
| **12** | **4,348** | **566** | Col-axis enum (`315.0s`) | **5** | **281** | **None published** | 288 | 42 | `[0, 1, 2, 7, 11]` |

*(Note: For `n = 7`, the tightest published upper bound is `a(7) <= 80` by `hexagon:2612.09183v1`, Dec 21/27, 2026; earlier `90` by Kudriashov and `97` by Withers.)*

## Summary of Verified Lower-Bound Witnesses (`n = 6..16`)
Prior published lower bounds (`https://oeis.org/A399138` & `hexagon:2612.03406v1`, Dec 2026): `a(7) >= 74` (Zhuang), `a(8) >= 94` (Kudriashov), `a(9) >= 117` (Usta), `a(10) >= 138` (Kudriashov), `a(11) >= 164` (Kudriashov); no published values for `n = 12..16`.

| `n` | `M` (`a(n) >=`) | `M / n^2` | `\|Stab(S)\|` | Status vs Published (Dec 2026) | Triples Checked | Collinear | Axis Layer Profile (`x = y = z` when symmetric) |
|---:|---:|---:|---:|---|---:|---:|---|
| 6 | **64** | 1.778 | 24 | Certified optimum (`a(6) = 64`) | 41,664 | 0 | `[12, 10, 10, 10, 10, 12]` |
| 7 | **73** | 1.490 | 6 | 1 below published `74` | 62,196 | 0 | `[13, 12, 9, 10, 9, 10, 10]` |
| 8 | **94** | 1.469 | 1 | **Ties** published `94` (asymmetric) | 134,044 | 0 | `x=[12,13,11,9,11,12,14,12]`, `y=[14,12,12,10,8,12,14,12]`, `z=[12,13,12,11,9,12,13,12]` |
| 9 | **116** | 1.432 | 12 | 1 below published `117` (`class=27` opt.) | 253,460 | 0 | `[14, 14, 12, 14, 8, 14, 12, 14, 14]` |
| 10 | **138** | 1.380 | 12 | **Ties** published `138` (`class=27`) | 428,536 | 0 | `[17, 16, 15, 11, 10, 10, 11, 15, 16, 17]` |
| 11 | **164** | 1.355 | 12 | **Ties** published `164` (`class=27`) | 721,764 | 0 | `[18, 19, 16, 12, 11, 12, 11, 12, 16, 19, 18]` |
| **12** | **192** | 1.333 | 12 | **New frontier lower bound** (`class=27`) | 1,161,280 | 0 | `[19, 20, 14, 15, 13, 15, 15, 13, 15, 14, 20, 19]` |
| **13** | **212** | 1.254 | 24 | **New frontier lower bound** (`class=30`) | 1,565,620 | 0 | `[18, 20, 16, 16, 16, 18, 4, 18, 16, 16, 16, 20, 18]` |
| **14** | **244** | 1.245 | 24 | **New frontier lower bound** (`class=30`) | 2,391,444 | 0 | `[22, 20, 26, 12, 18, 18, 6, 6, 18, 18, 12, 26, 20, 22]` |
| **15** | **268** | 1.191 | 24 | **New frontier lower bound** (`class=30`) | 3,172,316 | 0 | `[26, 20, 24, 22, 10, 14, 14, 8, 14, 14, 10, 22, 24, 20, 26]` |
| **16** | **296** | 1.156 | 24 | **New frontier lower bound** (`class=30`) | 4,278,680 | 0 | `[22, 24, 14, 22, 18, 14, 16, 18, 18, 16, 14, 18, 22, 14, 24, 22]` |

Total triples exhaustively verified: **14,211,004** (0 collinear).

## Zero-Trust One-Command Verification
```bash
# 1. File integrity
sha256sum -c SHA256SUMS.txt

# 2. All lower-bound witnesses (Python 3 stdlib only, zero floating-point ops)
python3 verify_all.py

# 3. All 2D layer files, D4 orbits, 2^n subset exclusions, completeness certs & sharpness witnesses
python3 verify_upper_bounds.py

# 4. Independent NO-symmetry C++20 re-verification of all 73 forbidden patterns (n = 8..12)
g++ -O3 -std=c++20 -fopenmp verify_ub_patterns.cpp -o /tmp/verify_ub_patterns
/tmp/verify_ub_patterns ./upper_bounds

# 5. Zero-dependency Lean 4.37.1 formalization & axiom audit (0 sorry, 0 Mathlib)
(cd lean && lake build)

# 6. Optional: independently re-run column-axis enumeration for L(11) and L(12)
g++ -O3 -std=c++20 -fopenmp indep_enum_col_2d.cpp -o /tmp/indep_enum_col_2d
/tmp/indep_enum_col_2d 11 ./upper_bounds/layers_n11.txt
/tmp/indep_enum_col_2d 12 ./upper_bounds/layers_n12.txt
```

## Lean 4.37.1 Formalization (`lean/`, Zero Mathlib, Zero `sorry`)
`lean/` provides a self-contained Lean 4.37.1 (`leanprover/lean4:v4.37.1`) formalization verified via `A399138/Audit.lean` (`#print axioms`, 0 `sorryAx`):

| Module | Main Theorems | Axioms Used (Lean 4.37.1) | External Assumption |
|---|---|---|---|
| `A399138/Defs.lean` | `lemma1_upper_bound`, `lemma2_collinear_iff_ratio`, `lemma2_affine_image_forbidden`, `noThreeInLine_of_checks` | `[propext, Classical.choice, Quot.sound]` only | None |
| `A399138/SubsetCover.lean` | `ub_n8` (`<=124`), `ub_n9` (`<=157`), `ub_n10` (`<=195`), `ub_n11` (`<=236`), `ub_n12` (`<=281`) | `[propext, Classical.choice, Quot.sound]` only (pure kernel `decide`) | Forbidden pattern list `pats{n}` |
| `A399138/PatternsN8N9.lean` | `a8_le_124_from_L8`, `a9_le_157_from_L9`, `existsPat0134_n9_pos_control` | Standard axioms + `._native.native_decide.ax_*` (bit-mask soundness is pure standard axioms) | `CompleteFullLayers` for `L(8), L(9)` (Kissat UNSAT) |
| `A399138/Witnesses.lean` | `witness6..16_len`, `witness6..16_valid`, `sharp8..12_len`, `sharp8..12_valid` | `_len`: pure kernel `decide`; `_valid`: standard axioms + `._native.native_decide.ax_*` | None |

## Archive Contents
- `paper/`: Publication-ready LaTeX preprint (`main.tex`) and compiled 6-page PDF (`a399138_preprint.pdf`).
- `lean/`: Zero-dependency Lean 4.37.1 formalization (`Defs.lean`, `SubsetCover.lean`, `Witnesses.lean`, `PatternsN8N9.lean`, `Audit.lean`).
- `witnesses/a399138_n{6..16}.json`: Canonical sorted-coordinate witnesses.
- `upper_bounds/layers_n{8..12}.txt`: Exhaustive lists of all `2n`-point 2D NTIL configurations (`A000755`).
- `upper_bounds/ub_report_n{8..12}.json`: Minimized forbidden pattern certificates and exact sharpness witnesses.
- `upper_bounds/completeness_cert.json`: Kissat SAT UNSAT (`n = 8..10`) and independent column-axis enumeration (`n = 11, 12`) certificates.
- `verify_all.py`, `verify_upper_bounds.py`, `verify_ub_patterns.cpp`, `indep_enum_col_2d.cpp`: Standalone zero-trust verification tools.
- `PROVENANCE.md`: Transparent AI/tool-use disclosure, verification chain, and Lean 4 axiom breakdown.
- `OEIS_SUBMISSION_DRAFT.txt`: Ready-to-submit OEIS `A399138` comment/link draft.
- `PAPER_DRAFT.md`: Concise Hexagon/arXiv-style preprint draft.
- `SHA256SUMS.txt`: SHA-256 manifest for all archive files.
