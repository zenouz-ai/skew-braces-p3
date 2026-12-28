# Skew braces of order p³: a formal classification and a duality

[![CI](https://github.com/zenouz-ai/skew-braces-p3/actions/workflows/ci.yml/badge.svg)](https://github.com/zenouz-ai/skew-braces-p3/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25665168.svg)](https://doi.org/10.5281/zenodo.25665168)
[![Lean 4.38.0-rc2](https://img.shields.io/badge/Lean-4.38.0--rc2-blue)](lean_src/lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)

> **Disclaimer.** This is a personal, non-commercial research project by Kayvan Nejabati Zenouz, maintained in a personal capacity. It is unrelated to and independent of my professional employment, and is not affiliated with any employer.

**Lean 4 proofs, computer checks and two papers.** AI agents wrote the formal proofs, Lean checks them, and the author chose the questions and approved the main statements.

<p align="center">
  <img src="docs/poster.png" alt="Skew braces of order p³: the symmetric table of results beside the Heisenberg group with 125 elements and its mirror image in a bronze gear ring" width="100%">
</p>

**Read:** [the mathematics](paper/main.pdf) · [how it was done with AI agents](process/main.pdf) · [the same results in the style of the thesis](thesis_style/main.pdf)

<p align="center">
  <img src="docs/duality.svg" alt="A skew brace with additive group N and multiplicative group G. Adding one form ω to the addition, and keeping the maps λ, gives its dual, with additive group G and multiplicative group N." width="820">
</p>

## What is proved

A skew brace is a set with two group operations linked by a weak distributive law. For a prime `p > 3` this repository proves in Lean:

- **Theorem A** (`main_table` in `TheoremA.lean`): the number of skew braces, up to isomorphism, and of Hopf–Galois structures for every pair of groups of order `p³`.
- **Theorem B** (`exists_braceIsoClasses_equiv` in `TheoremB.lean`): a skew brace of order `p³` whose two groups are not isomorphic has exactly one dual, with the same λ-map and the
  two groups exchanged. This explains why the tables are symmetric.
- **A limit** (`eTilde_CpFourth_M1xCp_lt` in `OrderP4.lean`): the symmetry fails at order `p⁴`, for the groups `C_p⁴` and `M₁ × C_p`.
- **A larger family** (`symmetry_of_cyclic_index_p` in `DualityCyclic.lean`): the symmetry holds for `C_{pⁿ⁻¹} × C_p` and `C_{pⁿ⁻¹} ⋊ C_p`, `3 ≤ n < p`.
- **Two corrections at `p = 3`** (`PrimeThree.lean`): `e(M₁, M₁) = 318` and `e(C₃³, M₁) = 1326`. The thesis has 317 and 1300.

The number of skew braces for each pair of groups, for `p > 3`. The table is symmetric, and Theorem B explains why.

| | `C_{p³}` | `C_{p²} × C_p` | `M₂` | `C_p³` | `M₁` |
|---|:-:|:-:|:-:|:-:|:-:|
| **`C_{p³}`** | 3 | 0 | 0 | 0 | 0 |
| **`C_{p²} × C_p`** | 0 | 9 | 4p + 1 | 0 | 0 |
| **`M₂`** | 0 | 4p + 1 | 4p² − 3p − 1 | 0 | 0 |
| **`C_p³`** | 0 | 0 | 0 | 5 | 2p + 1 |
| **`M₁`** | 0 | 0 | 0 | 2p + 1 | 2p² − p + 3 |

Here `C_p³` is the elementary abelian group `C_p × C_p × C_p`, and `M₁` and `M₂` are the non-abelian groups of order `p³`, of exponent `p` and `p²`.

No proof uses `sorry`, and only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

**What is not formalised:** the theorem of Greither and Pareigis, which relates the second count to field extensions (Lean uses Byott's formula as the definition), the other values for `p ≤ 3`
(checked by GAP), and the statements listed in Section 11 of the first paper.

## Status

The two papers are preprints and have not been peer reviewed. The third text, in the style of the thesis, was written by an AI system for reading side by side. Only AI systems have reviewed it.
In version 1.2.1 the labels in the first paper and in the third text say more exactly what Lean proves, three small Lean theorems are new, and some sentences are corrected. No theorem or number changed.
The statements proved on paper only are listed under "Status of this paper" in Section 11 of the first paper, and need the most care. To study a proof, open the Lean theorem named in the paper and follow it step by step, also with the help of an AI system.
Questions, corrections and simpler proofs are welcome as [issues](https://github.com/zenouz-ai/skew-braces-p3/issues).

## Contents

| Folder | |
|---|---|
| `paper/` | *Skew braces of order p³: a uniform classification, a duality, and a formal proof* |
| `process/` | *From a thesis to Lean and back*, on how this was done with AI agents, and the log of all agent runs (`runs.csv`) |
| `thesis_style/` | the results of the first paper, proved again with the generators and matrices of the thesis |
| `lean_src/` | the Lean project |
| `gap/`, `data/` | enumeration of all cases of order 8, 27 and 125; `gap/order_p4/` counts the pairs of groups of order 5⁴ |
| `corrections/` | errors found in the thesis and later slides. "Thesis line" means a line of its LaTeX source |
| `scripts/` | checks |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). GAP 4 with SmallGrp and Python 3 are needed for the other checks.

```bash
bash scripts/verify.sh
```

This downloads the compiled Mathlib (several GB), builds the project, and checks that every theorem named in the paper exists and uses only the three standard axioms.
`bash scripts/verify.sh --full` also repeats the enumeration, which takes several minutes.

The count for the groups of order 5⁴ is separate. It needs a C compiler and takes a few minutes:

```bash
mkdir -p /tmp/p4 && clang -O3 -o /tmp/count_p4 gap/order_p4/regular_types.c
echo 'P4:=5;; OUT:="/tmp/p4/";; KS:=[2..15];; Read("gap/groups_p4.g"); Read("gap/order_p4/groups_table.g");' | gap -q
for f in /tmp/p4/*; do /tmp/count_p4 "$f" all 6; done
```

Here `N` is the additive group and `R` the multiplicative group, and the column `all` is the number of regular subgroups.

## Sources

The classification was first obtained in the author's thesis, [*On Hopf–Galois structures and skew braces of order p³*](https://ore.exeter.ac.uk/repository/handle/10871/32248) (Exeter, 2018), and for the
Heisenberg group in [J. Algebra 524 (2019)](https://doi.org/10.1016/j.jalgebra.2019.01.012).

## Use of AI

The formal proofs were written by AI agents (Claude, Codex, Gemini and Grok) under the author's direction, and are checked by Lean. The second paper describes the process.

## Licence

The code is under the [Apache License 2.0](LICENSE). The three texts are © the author.
