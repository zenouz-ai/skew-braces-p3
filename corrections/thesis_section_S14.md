# Six small slips in thesis Section S14 (type C_{p²} × C_p)

Found by the planning agents for node 7, December 2026. Lines refer to `sources/thesis_order_p3.tex`.
None changes a result: the counts of Proposition P3 are proved in Lean for p > 3.

| Line | Printed | Should be |
|---|---|---|
| 1143 | conjugating by (c⁻¹, 0; −a, c⁻¹) gives ⟨e₂, e₁α₁^a α₃^c⟩ | conjugate by (1, 0; −ac⁻¹, c⁻¹). The printed matrix gives α₁^{ac²} |
| 1196 | a₁ = 0, …, p−1, and no range for c | a₁ = 1, …, p−1 as in E26, and c = 1, …, p−1 as in E23 |
| 1267 | ⟨−v₁e₁α₁, vα₃⟩ | ⟨−v₁e₂α₁, vα₃⟩ |
| 1339 | the commutator lies in ⟨pe₂⟩ | ⟨pe₁⟩ |
| 1357 | b₄r₃ pe₁ in the first formula | b₄r₃x₂ pe₁ |
| 1363 | r₃ begins −½as₁(x₂s₁−1) | −½ax₂s₁(x₂s₁−1) |

The last row was checked by computer for every parameter choice at p = 5 and 7: the corrected formula
always works, and the printed one works for fewer than half of the choices at p = 7. The others follow
from E13 and the surrounding text.
