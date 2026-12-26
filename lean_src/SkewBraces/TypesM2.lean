import SkewBraces.HolM2
import SkewBraces.OrbitsM2
import SkewBraces.TypesCp2xCp

set_option linter.style.header false

/-!
# Counts for the additive group M₂

Baer transport supplies the regular subgroup counts and identifies the conjugacy
relation used to count skew braces with additive group M₂.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

/-- Node 8, Step 5. Baer transport preserves the regular subgroup count for each group `G`. -/
theorem ePrime_M2 (hp : 2 < p) (G : Type*) [Group G] [Finite G] :
    ePrime G (M2 p) = ePrime G (Cp2xCp p) := by
  obtain ⟨e, _⟩ := exists_regSub_M2_equiv p hp G
  exact Nat.card_congr e

/-- `e(C_{p²} × C_p, M₂) = (2p − 1)(p − 1)p²`. -/
theorem hgs_Cp2xCp_M2 (hp : 3 < p) :
    hgsCount (Cp2xCp p) (M2 p) = (2 * (p : ℚ) - 1) * (p - 1) * p ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  rw [hgsCount, card_mulAut_Cp2xCp, card_mulAut_M2 p (Nat.lt_of_succ_lt hp),
    ePrime_M2 p (Nat.lt_of_succ_lt hp), ePrime_Cp2xCp_Cp2xCp p hp]
  push_cast [Nat.cast_sub (show 1 ≤ 2 * p by omega), Nat.cast_sub (show 1 ≤ p by omega)]
  field_simp

/-- `e(M₂, M₂) = (2p − 1)(p − 1)p²`. -/
theorem hgs_M2_M2 (hp : 3 < p) :
    hgsCount (M2 p) (M2 p) = (2 * (p : ℚ) - 1) * (p - 1) * p ^ 2 := by
  rw [hgsCount_self, ePrime_M2 p (Nat.lt_of_succ_lt hp), ePrime_M2_Cp2xCp p hp]
  push_cast [Nat.cast_sub (show 1 ≤ 2 * p by omega), Nat.cast_sub (show 1 ≤ p by omega)]
  rfl

private theorem isEmpty_regSub_M2 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    IsEmpty (RegSub G (M2 p)) := by
  obtain ⟨e, _⟩ := exists_regSub_M2_equiv p (Nat.lt_of_succ_lt hp) G
  have : Finite (RegSub G (Cp2xCp p)) := by unfold RegSub; infer_instance
  refine ⟨fun H => ?_⟩
  have hpos : 0 < eTilde G (Cp2xCp p) :=
    Nat.card_pos_iff.mpr ⟨⟨Quot.mk _ (e H)⟩, inferInstance⟩
  exact hpos.ne' (eTilde_eq_zero_Cp2xCp p hp hN hM)

/-- `e(G, M₂) = 0` for every other group `G`. -/
theorem hgsCount_eq_zero_M2 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    hgsCount G (M2 p) = 0 :=
  hgsCount_eq_zero_of_isEmpty (isEmpty_regSub_M2 p hp hN hM)

/-- `ẽ(G, M₂) = 0` for every other group `G`. -/
theorem eTilde_eq_zero_M2 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    eTilde G (M2 p) = 0 :=
  eTilde_eq_zero_of_isEmpty (isEmpty_regSub_M2 p hp hN hM)

private theorem m2ParamConj_iff_subgroup_map (hp : 2 < p) (q q' : Cp2xCpParam p) :
    M2ParamConj p q q' ↔ ∃ l r m, cp2xCpSubgroup p hp q' =
      (cp2xCpSubgroup p hp q).map (autConjHom (autMat p l r m 1)) := by
  constructor
  · rintro ⟨l, r, m, rfl⟩
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let x : ZMod (p ^ 2) := ((l : ZMod p).val : ZMod (p ^ 2))
    have hxred : redP p x = (l : ZMod p) := by simp [x]
    have hx : IsUnit x := (isUnit_iff_redP_ne_zero p x).mpr (hxred.symm ▸ Units.ne_zero l)
    have hL : Units.map (redP p) hx.unit = l := Units.ext (by simpa using hxred)
    refine ⟨hx.unit, r, m, ?_⟩
    simpa only [autConjHom, hL] using (cp2xCpSubgroup_map_conj p hp hx.unit r m 1 q).symm
  · rintro ⟨l, r, m, h⟩
    refine ⟨Units.map (redP p) l, r, m, cp2xCpSubgroup_injective p hp ?_⟩
    exact h.trans (cp2xCpSubgroup_map_conj p hp l r m 1 q)

/-- Node 8, Step 6. Brace classes are parameter orbits under matrices with last entry 1. -/
theorem eTilde_M2_eq_card_of_param (hp : 2 < p) {G : Type*} [Group G] [Finite G]
    {P : Cp2xCpParam p → Prop} (f : Subtype P ≃ RegSub G (Cp2xCp p))
    (hf : ∀ q, (f q).val = cp2xCpSubgroup p hp q.val) :
    eTilde G (M2 p) = Nat.card (Quot fun q q' : Subtype P => M2ParamConj p q.val q'.val) := by
  obtain ⟨e, he⟩ := exists_regSub_M2_equiv p hp G
  let g := f.trans e.symm
  symm
  apply Nat.card_congr (Quot.congr g ?_)
  intro q q'
  rw [he, show e (g q) = f q from e.apply_symm_apply _,
    show e (g q') = f q' from e.apply_symm_apply _, hf, hf]
  exact m2ParamConj_iff_subgroup_map p hp q.val q'.val

end SkewBraces.OrderP3
