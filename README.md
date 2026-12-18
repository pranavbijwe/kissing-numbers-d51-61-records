# High-Dimensional Kissing Numbers ($d = 51\dots 61$) — Certified Improvements Over `arXiv:2611.01906`

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(0%20sorry)-blue)](KissingLiftCore.lean)
[![Exact Integer Verification](https://img.shields.io/badge/Verification-Zero--Trust%20Exact%20Integer%20%2B%20Z%5B%E2%88%9AR%5D-brightgreen)](verify_all11_exact.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

**Author:** Pranav Bijwe  
**Date:** December 17, 2026 *(benchmark note updated December 18, 2026)*

> [!IMPORTANT]
> **Priority & Benchmark Clarification (Not World Records):** The constructions in this repository improve upon the 7,193-line $P_{48p}$ antipodal block-lift baseline published in Dmitry Kamenetsky's `arXiv:2611.01906` (November 1, 2026) and [`dimkadimon/KissingNumbers`](https://github.com/dimkadimon/KissingNumbers). However, they are **not** overall state-of-the-art kissing-number lower bounds: substantially stronger constructions across all dimensions $d = 49\dots 61$ (for example, $d = 51$: $52{,}509{,}956$; $d = 60$: $86{,}423{,}592$; $d = 61$: $122{,}604{,}210$) were already published earlier in November 2026 in [`alexlegeartis/KissingNumbers`](https://github.com/alexlegeartis/KissingNumbers). This repository is preserved strictly as a self-contained, exact-verified optimization artifact relative to `arXiv:2611.01906`.

## Result

Building on Dmitry Kamenetsky's antipodal block lift construction (*Improved lower bounds for the kissing number in dimensions 49 to 61*, `arXiv:2611.01906`, November 2026; [`dimkadimon/KissingNumbers`](https://github.com/dimkadimon/KissingNumbers)), we improve upon that paper's lower bounds in **every single non-optimal dimension $d = 51, 52, \dots, 61$** within the fixed 7,193-line $P_{48p}$ class ($d = 49, 50$ already attain the theoretical zero-overlap ceiling $\mathrm{loss} = 0$ for this class, and our $d = 51$ construction attains that exact $\mathrm{loss} = 0$ ceiling as well).

Across all 11 dimensions, the exact integer automorphism families add **+41,608 touching spheres** over the `arXiv:2611.01906` baseline (including **+16,508 spheres** in dimension $61$):

| Dim $d$ | $k = d-48$ | Tail ($2t$) | $t$ | `arXiv:2611.01906` Baseline ($N_{\text{old}}$) | **Certified Bound ($N_{\text{new}}$)** | Overlap Loss ($7193t - S$) | Gain vs. `arXiv:2611.01906` ($\Delta N$) | Certificate File |
|---:|---:|---|---:|---:|---:|---:|---:|---|
| 49 | 1 | $A_1$ (2) | 1 | 52,430,388 | 52,430,388 *(exact ceiling)* | 0 | — | — |
| 50 | 2 | $A_2$ (6) | 3 | 52,459,164 | 52,459,164 *(exact ceiling)* | 0 | — | — |
| **51** | 3 | $A_3$ (12) | 6 | 52,502,324 | **52,502,328** | **0** *(exact ceiling)* | **+4** | `families/family_d51_t6.npz` |
| **52** | 4 | $D_4$ (24) | 12 | 52,588,576 | **52,588,596** | 30 | **+20** | `families/family_d52_t12.npz` |
| **53** | 5 | $D_5$ (40) | 20 | 52,703,384 | **52,703,462** | 149 | **+78** | `families/family_d53_t20.npz` |
| **54** | 6 | $E_6$ (72) | 36 | 52,932,310 | **52,932,502** | 733 | **+192** | `families/family_d54_t36.npz` |
| **55** | 7 | $E_7$ (126) | 63 | 53,316,308 | **53,316,802** | 2,821 | **+494** | `families/family_d55_t63.npz` |
| **56** | 8 | $E_8$ (240) | 120 | 54,117,390 | **54,118,386** | 12,087 | **+996** | `families/family_d56_t120.npz` |
| **57** | 9 | $P_{9a}$ (306) | 153 | 54,574,792 | **54,576,416** | 20,474 | **+1,624** | `families/family_d57_t153.npz` |
| **58** | 10 | $P_{10b}$ (510) | 255 | 55,960,474 | **55,965,254** | 59,843 | **+4,780** | `families/family_d58_t255.npz` |
| **59** | 11 | $P_{11c}$ (604) | 302 | 56,583,474 | **56,590,892** | 85,142 | **+7,418** | `families/family_d59_t302.npz` |
| **60** | 12 | $K_{12}$ (756) | 378 | 57,573,374 | **57,582,868** | 135,898 | **+9,494** | `families/family_d60_t378.npz` |
| **61** | 13 | $P_{13}$ (1,154) | 577 | 60,057,914 | **60,074,422** | 321,727 | **+16,508** | `families/family_d61_64k.npz` |
| **Total** | — | — | **1,922** | — | **11/11 `arXiv:2611.01906` baselines improved** | — | **+41,608** | — |

## How These Bounds Were Obtained

Using the same 7,193-line base class $C_0 \subset P_{48p}^{\min}$ (max $|\langle c, c'\rangle| \le 1/3$) and the same $k$-dimensional kissing tails ($A_3, D_4, D_5, E_6, E_7, E_8, P_{9a}, P_{10b}, P_{11c}, K_{12}, P_{13}$) as `arXiv:2611.01906`, we:
1. Generated much larger verified pools of exact integer automorphisms of $P_{48p}$ (32,000–128,000 matrices satisfying $M G M^T = G$ exactly), compared to the 4,000-automorphism pool used in the original paper.
2. Applied fast iterated local search (1-swap / ruin-and-recreate max-coverage optimization) directly over the exact line-union cardinality $S = \bigl|\bigcup_{i=1}^t C_0 M_i\bigr|$.

## Independent Zero-Trust Verification

Every single dimension is verified from scratch with **zero floating-point comparisons, zero hashing, and zero `int8` truncation**:

### 1. Full 11-Dimension Exact Verifier (`~53 seconds` for all 11 dimensions)
Requires Python 3 + `numpy`:
```bash
python3 verify_all11_exact.py
```
This standalone script independently checks:
- Exact symmetry, evenness, positive definiteness (arbitrary-precision Bareiss leading principal minors), and unimodularity ($\det G = 1$) of Gabriele Nebe's `p48p_gram.npy` (plus weight-24 modular-form uniqueness of $|P_{48p}^{\min}| = 52{,}416{,}000$ given minimum squared norm $6$).
- All 7,193 lines of $C_0$ have exact norm $6$, and all $25{,}866{,}028$ off-diagonal pairs satisfy $|c G c'^T| \le 2$.
- All **1,922 automorphism matrices** across `d = 51..61` satisfy $M_i G M_i^T = G$ in provably overflow-free `int64` (plus arbitrary-precision Python `int` spot checks) and are pairwise distinct up to $\pm 1$.
- Every coordinate of $C_0 M_i$ lies in `[-21, 22]` (zero overflow), and exact 384-byte `np.unique` reproduces every union size $S$ and sphere count $N = 52{,}416{,}000 + 2S + 2t$.
- All 11 Euclidean tails ($A_3$–$E_8$, $P_{9a}$, $P_{10b}$, $P_{11c}$, $K_{12}$ explicitly constructed in $\mathbb{Z}[\omega]^6$, and $P_{13}$ in $\mathbb{Z}[\sqrt{3}]^{13}$) satisfy exact pairwise inner product $\le 1/2$ with zero violations.

### 2. Lean 4.37.0 Formal Proof of the Antipodal Block Lift Theorem (`~1 second`)
```bash
lean KissingLiftCore.lean
```
Compiles with zero `sorry`, zero `native_decide`, and zero custom axioms, proving all 6 pairwise inner-product bounds ($\le 1/2$), unit-norm preservation, and the cardinality identity $|X| = |C| + 2S + 2t$.

## Methodology, AI Disclosure & Acknowledgments

In accordance with arXiv and standard mathematical research transparency conventions (where AI systems are transparently disclosed and credited rather than listed as co-authors, and the human author takes full scholarly responsibility):

- **Human direction & authorship:** Pranav Bijwe conceived the research effort, directed the hybrid multi-agent discovery-and-verification workflow, and assumes full responsibility for all artifacts in this repository.
- **Exploratory search & max-coverage optimization:** **DeepSeek (`deepseek-v4.1-flash`)** (via OpenCode) generated the 32k–128k automorphism pools and ran the iterated local search / ruin-and-recreate max-coverage sweep across all dimensions $d = 51\dots 61$.
- **Orchestration, zero-trust independent verification & Lean formalization:** **Google Antigravity (Gemini / Neon)** coordinated the workflow, authored the standalone zero-trust verifier (`verify_all11_exact.py`) from scratch without importing any search or external helper code, independently constructed and checked all 11 algebraic tails (including Coxeter–Todd $K_{12}$), and authored the Lean 4.37.0 formal proof (`KissingLiftCore.lean`).

**Verification scope.** The exact verifier checks the submitted families. Lean checks the lift identities. Its numerical examples `count_d61_lift` and `improvement_over_arXiv_2611_01906` use the earlier dimension-61 count of 60,061,896. For the final family in the table, the verifier gives $S=3,828,634$, so the same identity gives $52,416,000+2(3,828,634)+2(577)=60,074,422$. The earlier public constructions cited above remain stronger.

## Attribution & References
- **D. Kamenetsky**, *Improved lower bounds for the kissing number in dimensions 49 to 61*, `arXiv:2611.01906` (November 2026), and [`github.com/dimkadimon/KissingNumbers`](https://github.com/dimkadimon/KissingNumbers) (MIT License — source of `p48p_gram.npy`, `class_p48_7077.npy`, `class_patch.json`, and tail coordinate files in `data/`).
- **G. Nebe**, *Some cyclo-quaternionic lattices*, J. Algebra **199** (1998), 472–498 (Catalogue of Lattices $P_{48p}$).
- **H. Yang et al.**, Antipodal block lift theorem for kissing numbers (cited in `arXiv:2611.01906`).
