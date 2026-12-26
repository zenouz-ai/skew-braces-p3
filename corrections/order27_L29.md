# Correction: two Hopf–Galois counts of order 27

Kayvan Nejabati Zenouz, December 2026

In my thesis, *On Hopf–Galois structures and skew braces of order p³* (Exeter, 2018), two entries of
Theorem 1.3 (label T3, extensions of degree 27) are too small. Here M₁ is the Heisenberg group of order 27.

| Entry | Printed | Corrected |
|---|---:|---:|
| e(M₁, M₁) | 317 | **318** |
| e(C₃³, M₁) | 1300 | **1326** |

## The error

The error is in Lemma L29, which lists the regular subgroups H of Hol(M₁) with |Θ(H)| = p for p = 3.
For H ∩ M₁ = ⟨ρ, τ⟩ and a₂ = 0, I listed three families with one shared range a = 1, …, p−1:

⟨ρ, τ, σα₁ᵃα₃⟩ ≅ C₃³,  ⟨ρ, τ, σα₁ᵃ⟩ ≅ M₁,  ⟨ρ, τ, σα₁ᵃα₃⁻¹⟩ ≅ M₁.

Only the middle family must exclude a = 0, where it gives M₁ itself, with |Θ(H)| = 1. The other two should
run over a = 0, …, p−1. The shared range therefore omits exactly two regular subgroups:

- ⟨ρ, τ, σα₃⟩ ≅ C₃³
- ⟨ρ, τ, σα₃⁻¹⟩ ≅ M₁

So L29 should give 44 regular subgroups isomorphic to M₁, not 43, and 12 isomorphic to C₃³, not 11.

## Corrected counts

By Byott's formula, e(G, M₁) = |Aut G| / |Aut M₁| · e′(G, M₁), where e′ counts regular subgroups of
Hol(M₁) isomorphic to G. The factor is 1 for G = M₁ and 11232/432 = 26 for G = C₃³.

| G | e′ for \|Θ(H)\| = 1, 3, 9, 27 | Total e′ | e(G, M₁) |
|---|---|---:|---:|
| M₁ | 1, **44**, 57, 216 | 318 | 318 |
| C₃³ | 0, **12**, 39, 0 | 51 | 26 · 51 = 1326 |

The corrected value also satisfies |Aut N| e(G, N) = |Aut G| e(N, G) for G = C₃³ and N = M₁:
432 · 1326 = 11232 · 51, where e(M₁, C₃³) = 51 is as printed. The printed 1300 does not.

## What does not change

- **Skew brace counts.** The omitted subgroups are Aut(M₁)-conjugate to listed ones, and L29 already uses
  them as class representatives. So ẽ(M₁, M₁) = 14 and ẽ(C₃³, M₁) = 5 stand.
- **The results for p > 3.** There the corresponding lists (E50, E51) include a = 0. This covers the general
  thesis theorems and *Skew Braces and Hopf–Galois Structures of Heisenberg Type* (J. Algebra, 2019),
  which assumes p > 3.

## Where the old values appear

- Thesis: L29, Corollary C21, Proposition P11, Theorem 1.3 (T3) and its restatement (TT3).
- Slides on type C_{pⁿ} ⋊ C_p: the table of e(G, N) for p = 3.

In C21, the corrected values are e(M₁, M₁, 3) = 44 and e(C₃³, M₁, 3) = 26 · 12 = 312.

## How to check

From the repository root, in GAP 4 with SmallGrp:

    gap -q -b --quitonbreak gap/check_27_M1.g

This enumerates all regular subgroups of Hol(M₁) and stops with an error if any count above for e′, e or
ẽ differs. A hand argument for the |Θ(H)| = 3 counts is in `notes/observations.md`.
The values `e′` and `e` for these two groups are also proved in Lean (`lean_src/SkewBraces/PrimeThree.lean`); the skew brace counts are not.
