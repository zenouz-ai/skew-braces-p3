import SkewBraces.Groups
import SkewBraces.Cp3
import SkewBraces.OrbitsCp2xCp
import SkewBraces.TypesCp2xCp
import SkewBraces.TypesM2
import SkewBraces.OrbitsCpCubed
import SkewBraces.OrbitsM1

/-!
# Skew braces of order p³ (thesis, Theorems 1.1 and 1.2)

The five groups of order `p³` (`Cp3`, `Cp2xCp`, `CpCubed`, `M1`, `M2`) and their
orders, non-abelianness, and conjugation relations are in `Groups.lean`.
This file records the counting theorems: the `N = C_{p³}` counts
(`eTilde_Cp3_Cp3` and `hgs_Cp3_Cp3`, via `Cp3.lean`) and the numbers of skew braces of type
`C_{p²} × C_p` (`eTilde_Cp2xCp_Cp2xCp` and `eTilde_M2_Cp2xCp`); the other counts for that type
are in `TypesCp2xCp.lean`.
The counts for types `M₂`, `C_p³` and `M₁` are at the end of `TypesM2.lean`, `CountsCpCubed.lean`,
`OrbitsCpCubed.lean` and `TypesM1.lean`. No draft theorem remains.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

/-! ## Theorem 1.2 of the thesis (p > 3): numbers of skew braces -/

theorem eTilde_Cp3_Cp3 (hp : 3 < p) : eTilde (Cp3 p) (Cp3 p) = 3 :=
  eTilde_Cp3_Cp3_eq p hp
/-- Thesis Proposition P3 (Section 4 of the paper):
`ẽ(C_{p²} × C_p, C_{p²} × C_p) = 9`. -/
theorem eTilde_Cp2xCp_Cp2xCp (hp : 3 < p) : eTilde (Cp2xCp p) (Cp2xCp p) = 9 := by
  -- Regular subgroups are parameters, and `Aut N`-conjugacy is equality up to Step 13.
  rw [← card_orbits_of_eq p (Nat.lt_of_succ_lt hp)]
  exact (Nat.card_congr (Quot.congr (Equiv.ofBijective _ (regSub_Cp2xCp_Cp2xCp_bijective p hp))
    fun q q' => (autConj_cp2xCpSubgroup_iff p (Nat.lt_of_succ_lt hp) q.val q'.val).symm)).symm
/-- Thesis Theorem 1.2. `ẽ(C_{p²} × C_p, M₂) = 4p + 1`. -/
theorem eTilde_Cp2xCp_M2 (hp : 3 < p) : eTilde (Cp2xCp p) (M2 p) = 4 * p + 1 := by
  have hp' : 2 < p := Nat.lt_of_succ_lt hp
  exact (eTilde_M2_eq_card_of_param p hp'
    (Equiv.ofBijective _ (regSub_Cp2xCp_Cp2xCp_bijective p hp)) (fun _ => rfl)).trans
    (card_m2Orbits_of_eq p hp')
/-- Thesis Theorem 1.2: there are five abelian brace classes of type `C_p³`. -/
theorem eTilde_CpCubed_CpCubed (hp : 3 < p) : eTilde (CpCubed p) (CpCubed p) = 5 :=
  eTilde_CpCubed_CpCubed_eq p hp
/-- Thesis Theorem 1.2. `ẽ(C_p³, M₁) = 2p + 1`. -/
theorem eTilde_CpCubed_M1 (hp : 3 < p) : eTilde (CpCubed p) (M1 p) = 2 * p + 1 :=
  eTilde_CpCubed_M1_eq p hp
/-- Thesis Theorem 1.2: there are `2p + 1` non-abelian brace classes of type `C_p³`. -/
theorem eTilde_M1_CpCubed (hp : 3 < p) : eTilde (M1 p) (CpCubed p) = 2 * p + 1 :=
  eTilde_M1_CpCubed_eq p hp
/-- Thesis Theorem 1.2. `ẽ(M₁, M₁) = 2p² − p + 3`. -/
theorem eTilde_M1_M1 (hp : 3 < p) : eTilde (M1 p) (M1 p) = 2 * p ^ 2 - p + 3 :=
  eTilde_M1_M1_eq p hp
/-- Thesis Proposition P3 (Section 4 of the paper):
`ẽ(M₂, C_{p²} × C_p) = 4p + 1`. -/
theorem eTilde_M2_Cp2xCp (hp : 3 < p) : eTilde (M2 p) (Cp2xCp p) = 4 * p + 1 := by
  -- Regular subgroups are parameters, and `Aut N`-conjugacy is equality up to Step 13.
  rw [← card_orbits_of_ne p (Nat.lt_of_succ_lt hp)]
  exact (Nat.card_congr (Quot.congr (Equiv.ofBijective _ (regSub_M2_Cp2xCp_bijective p hp))
    fun q q' => (autConj_cp2xCpSubgroup_iff p (Nat.lt_of_succ_lt hp) q.val q'.val).symm)).symm
/-- Thesis Theorem 1.2. `ẽ(M₂, M₂) = 4p² − 3p − 1`. -/
theorem eTilde_M2_M2 (hp : 3 < p) : eTilde (M2 p) (M2 p) = 4 * p ^ 2 - 3 * p - 1 := by
  have hp' : 2 < p := Nat.lt_of_succ_lt hp
  rw [eTilde_M2_eq_card_of_param p hp'
    (Equiv.ofBijective _ (regSub_M2_Cp2xCp_bijective p hp)) (fun _ => rfl),
    card_m2Orbits_of_ne p hp']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
  simp only [Nat.add_sub_cancel_left]
  rw [← Nat.sub_add_eq]
  exact Nat.eq_sub_of_add_eq (by ring)

/-! ## Theorem 1.1 (p > 3): Hopf–Galois structures, two examples -/

theorem hgs_Cp3_Cp3 (hp : 3 < p) : hgsCount (Cp3 p) (Cp3 p) = (p : ℚ) ^ 2 :=
  hgsCount_Cp3_Cp3 p hp
/-- Thesis Theorem 1.1. `e(M₁, M₁) = (2p³ − 3p + 1)p²`. -/
theorem hgs_M1_M1 (hp : 3 < p) :
    hgsCount (M1 p) (M1 p) = (2 * (p : ℚ) ^ 3 - 3 * p + 1) * p ^ 2 := by
  have h3p : 3 * p ≤ 2 * p ^ 3 := by nlinarith [Nat.pow_le_pow_left hp.le 2, pow_succ p 2]
  rw [hgsCount_self, ePrime_M1_M1 p hp]
  push_cast [Nat.cast_sub h3p]
  rfl

end SkewBraces.OrderP3
