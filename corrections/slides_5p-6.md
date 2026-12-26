# Correction: 5p−6, not 5p−7, in the slides on type C_{pⁿ} ⋊ C_p

Kayvan Nejabati Zenouz, December 2026

My slides on skew braces of type M_ε = C_{pⁿ} ⋊ C_p (p > 3; M₀ nonabelian, M₁ abelian) state that there are
5p−7 M₀-skew braces of M₀ type with |Θ(G)| = p. The number should be

**ẽ(M₀, M₀, p) = 5p−6.**

The slip is only in the statement of the Proposition (frame "Example |Θ(G)| = p"), where 5p−7 appears twice.
The families on the next frame are correct and already give 5p−6.

## Recount

Here δ is a non-square mod p, and aᵢ runs over residues mod p. By the lemma on Aut(M_ε),
|Aut(M₀)| = (p−1)pⁿ⁺¹. The last column is |Aut(M₀)| / |Aut_Br|, the number of regular subgroups in each class.

| Skew brace | Parameters | Number | Class size |
|---|---|---:|---:|
| ⟨τ, σα₁^{pⁿ⁻²}⟩ | none | 1 | p−1 |
| ⟨τ, σα₃^{a₃}⟩ | a₃ ≠ 0, 1 | p−2 | p |
| ⟨τ, σα₂ᵗα₃^{a₃}⟩ | a₃ ≠ 1, t = 1, δ | 2(p−1) | p(p−1)/2 |
| ⟨σ, τα₁^{a₁pⁿ⁻²}⟩ | a₁ ≠ −1, 0 | p−2 | p |
| ⟨σ, τα₁^{a₁pⁿ⁻²}α₃⟩ | a₁ ≠ −1 | p−1 | p(p−1) |

The number of classes is 1 + (p−2) + 2(p−1) + (p−2) + (p−1) = **5p−6**.

## What does not change

Adding the class sizes over these same 5p−6 skew braces gives

(p−1) + 2p(p−2) + 2p(p−1)² = 2p³ − 2p² − p − 1,

which is the value of e(M₀, M₀, p) stated in the slides. The Hopf–Galois count therefore stands.

## Agreement with my thesis

For n = 2 the group M₀ is the group M₂ of my thesis. Lemma L14 and Corollary C6 there prove both
ẽ(M₂, M₂, p) = 5p−6 and e(M₂, M₂, p) = 2p³ − 2p² − p − 1 for p > 3.

## How to check

From the repository root:

    python3 scripts/check_slides_m_eq_p.py                  # n = 2, 3 and p = 5, 7
    gap -q -b --quitonbreak gap/projection_check.g          # n = 3 and p = 5, 7

| p | Skew braces (5p−6) | Regular subgroups |
|---:|---:|---:|
| 5 | 19 | 194 |
| 7 | 29 | 580 |

The Python check does not use GAP. It also confirms that the class sizes are those in the table above.

For general n, the count assumes that the slides' list of families is complete and without repetition.
The enumeration confirms this only in the cases above, and nothing here has been formalised in Lean.
