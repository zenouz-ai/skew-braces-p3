import SkewBraces.CompleteCp2xCp
import SkewBraces.Recognition
import SkewBraces.Byott

set_option linter.style.header false

/-!
# Isomorphism types and Hopf–Galois counts for `C_{p²} × C_p`

Steps 10–12 of the order-`p³` plan, for `p > 3`: the subgroup with parameters `(a, b, c, s, t)`
is isomorphic to `C_{p²} × C_p` if `c = s` and to `M₂` if `c ≠ s`. Counting parameters gives
`e'(G, N)` and `e(G, N)` for `N = C_{p²} × C_p` and every finite group `G`.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- In a group of order `p³`, an element of order `p²` and an element outside the subgroup it
generates together generate the group. -/
private theorem closure_eq_top {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) {g h : H}
    (hg : orderOf g = p ^ 2) (hh : h ∉ Subgroup.zpowers g) : Subgroup.closure {g, h} = ⊤ := by
  have hp : p.Prime := Fact.out
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 3 hp.ne_zero)
  have hle : Subgroup.zpowers g ≤ Subgroup.closure {g, h} :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  obtain ⟨i, hi, hK⟩ := (Nat.dvd_prime_pow hp).mp
    (hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.closure {g, h}))
  obtain hi | rfl : i ≤ 2 ∨ i = 3 := by omega
  · have heq := Subgroup.eq_of_le_of_card_ge hle
      (by rw [hK, Nat.card_zpowers, hg]; exact Nat.pow_le_pow_right hp.pos hi)
    exact absurd (heq ▸ Subgroup.subset_closure (by simp)) hh
  · exact Subgroup.eq_top_of_card_eq _ (hK.trans hcard.symm)

/-- If `g` has order `p²`, every `h ∈ ⟨g⟩` with `h^p = 1` is a power of `g^p`. -/
private theorem exists_eq_pow_pow {H : Type*} [Group H] {g h : H} (hg : orderOf g = p ^ 2)
    (hh : h ^ p = 1) (hmem : h ∈ Subgroup.zpowers g) : ∃ m : ℕ, h = (g ^ p) ^ m := by
  have hp : p.Prime := Fact.out
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (hg ▸ pow_pos hp.pos 2)
  obtain ⟨k, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hmem
  have hdvd : p * p ∣ k * p := by
    rw [← sq, ← hg]
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact hh)
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd
  exact ⟨m, pow_mul g p m⟩

/-- Step 10: generators `g`, `h` over `e₁`, `e₂`, with relation (6.1) for `k ≡ s - c (mod p)`. -/
private theorem exists_generators (hp : 3 < p) (q : Cp2xCpParam p) {k : ℕ}
    (hk : (k : ZMod p) = q.val.2.2.2.1 - q.val.2.2.1) :
    ∃ g h : cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q,
      g ^ p ^ 2 = 1 ∧ h ^ p = 1 ∧ h * g = g ^ (1 + k * p) * h ∧ Subgroup.closure {g, h} = ⊤ := by
  have hreg := cp2xCpSubgroup_isRegular p (Nat.lt_of_succ_lt hp) q
  let g : cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q :=
    ⟨⟨(ofAdd 1, ofAdd 0), sylAut p q.val.1 q.val.2.1 q.val.2.2.1⟩, by
      simpa [mem_cp2xCpSubgroup] using (cp2xCpLam_e1 p q).symm⟩
  let h : cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q :=
    ⟨⟨(ofAdd 0, ofAdd 1), sylAut p q.val.2.2.2.1 0 q.val.2.2.2.2⟩, by
      simpa [mem_cp2xCpSubgroup] using (cp2xCpLam_e2 p q).symm⟩
  have hgp (m : ℕ) : ((g ^ p) ^ m).val =
      SemidirectProduct.inl (ofAdd (m * p : ZMod (p ^ 2)), 1) := by
    rw [Subgroup.coe_pow, Subgroup.coe_pow, hol_cp2xCp_pow_p p hp rfl, cp2xCp_pow_p, ← map_pow]
    simp [g, ← ofAdd_nsmul]
  have hhp : h ^ p = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, hol_cp2xCp_pow_p p hp rfl, cp2xCp_pow_p]
    simp [h, ← Prod.one_eq_mk]
  have hgp2 : g ^ p ^ 2 = 1 := by
    rw [show g ^ p ^ 2 = (g ^ p) ^ p from (congrArg (g ^ ·) (sq p)).trans (pow_mul g p p)]
    apply Subtype.ext
    rw [hgp, ← Nat.cast_mul, ← sq, ZMod.natCast_self]
    rfl
  have hgp1 : g ^ p ≠ 1 := by
    intro he
    have h1 := hgp 1
    rw [he, one_pow] at h1
    have h2 : (p : ZMod (p ^ 2)) * 1 = 0 := by
      simpa using (congrArg (fun w : Hol (Cp2xCp p) => toAdd w.left.1) h1).symm
    simpa using (p_mul_eq_zero_iff p 1).mp h2
  have hord : orderOf g = p ^ 2 := orderOf_eq_prime_pow (by simpa using hgp1) hgp2
  refine ⟨g, h, hgp2, hhp, ?_, closure_eq_top p ?_ hord fun hmem => ?_⟩
  · -- Both sides lie in the regular subgroup, so it is enough to compare left parts.
    have hkp : mulP p q.val.2.2.2.1 = k * p + mulP p q.val.2.2.1 := by
      rw [← sub_eq_iff_eq_add, ← map_sub, ← hk, ← map_natCast (redP p), mulP_redP, mul_comm]
    have hpow : g ^ (1 + k * p) = (g ^ p) ^ k * g := by
      rw [add_comm, pow_succ g, mul_comm k, pow_mul g]
    apply ((isRegular_iff_bijective _).mp hreg).1
    simp only [holAct, map_one, mul_one, hpow, Subgroup.coe_mul, hgp, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      MonoidHom.id_apply, one_mul, MulAut.one_apply, g, h, sylAut_apply]
    apply Prod.ext <;> apply toAdd.injective
    · simp [hkp]
      ring
    · simp
  · exact (card_eq_of_isRegular hreg).trans (card_Cp2xCp p)
  · obtain ⟨m, hm⟩ := exists_eq_pow_pow p hord hhp hmem
    have h1 := (congrArg Subtype.val hm).trans (hgp m)
    exact one_ne_zero (congrArg (fun w : Hol (Cp2xCp p) => toAdd w.left.2) h1)

/-- Step 10: if `c = s`, the subgroup is isomorphic to `C_{p²} × C_p`. -/
theorem cp2xCpSubgroup_iso_Cp2xCp (hp : 3 < p) (q : Cp2xCpParam p)
    (hq : q.val.2.2.1 = q.val.2.2.2.1) :
    Nonempty (cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q ≃* Cp2xCp p) := by
  obtain ⟨g, h, hg, hh, hrel, hgen⟩ := exists_generators p hp q (k := 0) (by simp [hq])
  exact nonempty_mulEquiv_Cp2xCp p
    ((card_eq_of_isRegular (cp2xCpSubgroup_isRegular p _ q)).trans (card_Cp2xCp p))
    hg hh (by simpa using hrel) hgen

/-- Step 10: if `c ≠ s`, the subgroup is isomorphic to `M₂`. -/
theorem cp2xCpSubgroup_iso_M2 (hp : 3 < p) (q : Cp2xCpParam p)
    (hq : q.val.2.2.1 ≠ q.val.2.2.2.1) :
    Nonempty (cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q ≃* M2 p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hk := ZMod.natCast_zmod_val (q.val.2.2.2.1 - q.val.2.2.1)
  obtain ⟨g, h, hg, hh, hrel, hgen⟩ := exists_generators p hp q hk
  refine nonempty_mulEquiv_M2_of_not_dvd p
    ((card_eq_of_isRegular (cp2xCpSubgroup_isRegular p _ q)).trans (card_Cp2xCp p))
    ?_ hg hh (mul_inv_eq_iff_eq_mul.mpr hrel) hgen
  rw [← ZMod.natCast_eq_zero_iff, hk, sub_eq_zero]
  exact hq.symm

/-- Step 11: the parameters with `c = s` list the regular subgroups isomorphic to
`C_{p²} × C_p`. -/
theorem regSub_Cp2xCp_Cp2xCp_bijective (hp : 3 < p) :
    Function.Bijective (fun q : {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} =>
      (⟨cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q.val,
        cp2xCpSubgroup_isRegular p (Nat.lt_of_succ_lt hp) q.val,
        cp2xCpSubgroup_iso_Cp2xCp p hp q.val q.property⟩ : RegSub (Cp2xCp p) (Cp2xCp p))) := by
  constructor
  · intro q q' h
    exact Subtype.ext (cp2xCpSubgroup_injective p (Nat.lt_of_succ_lt hp) (congrArg Subtype.val h))
  · rintro ⟨H, hreg, ⟨e⟩⟩
    obtain ⟨q, rfl⟩ := exists_cp2xCpParam_of_isRegular p hp hreg
    refine ⟨⟨q, by_contra fun hq => ?_⟩, rfl⟩
    obtain ⟨f⟩ := cp2xCpSubgroup_iso_M2 p hp q hq
    exact (isEmpty_mulEquiv_Cp2xCp_M2 p).false (e.symm.trans f)

/-- Step 11: the parameters with `c ≠ s` list the regular subgroups isomorphic to `M₂`. -/
theorem regSub_M2_Cp2xCp_bijective (hp : 3 < p) :
    Function.Bijective (fun q : {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} =>
      (⟨cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q.val,
        cp2xCpSubgroup_isRegular p (Nat.lt_of_succ_lt hp) q.val,
        cp2xCpSubgroup_iso_M2 p hp q.val q.property⟩ : RegSub (M2 p) (Cp2xCp p))) := by
  constructor
  · intro q q' h
    exact Subtype.ext (cp2xCpSubgroup_injective p (Nat.lt_of_succ_lt hp) (congrArg Subtype.val h))
  · rintro ⟨H, hreg, ⟨e⟩⟩
    obtain ⟨q, rfl⟩ := exists_cp2xCpParam_of_isRegular p hp hreg
    refine ⟨⟨q, fun hq => ?_⟩, rfl⟩
    obtain ⟨f⟩ := cp2xCpSubgroup_iso_Cp2xCp p hp q hq
    exact (isEmpty_mulEquiv_Cp2xCp_M2 p).false (f.symm.trans e)

/-- The equation `b * t = 0` does not involve `s`, so `s` may be replaced freely. -/
private theorem card_param_eq :
    Nat.card {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} = (2 * p - 1) * p ^ 2 := by
  let e : {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} × ZMod p ≃ Cp2xCpParam p :=
    { toFun := fun ⟨⟨⟨(a, b, c, _, t), hbt⟩, _⟩, s⟩ => ⟨(a, b, c, s, t), hbt⟩
      invFun := fun ⟨(a, b, c, s, t), hbt⟩ => (⟨⟨(a, b, c, c, t), hbt⟩, rfl⟩, s)
      left_inv := by
        rintro ⟨⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hcs⟩, s'⟩
        obtain rfl : c = s := hcs
        rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_zmod, card_param, pow_succ, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos h

/-- The remaining parameters have `c ≠ s`. -/
private theorem card_param_ne :
    Nat.card {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} =
      (2 * p - 1) * (p - 1) * p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (Cp2xCpParam p) := Subtype.finite
  have h := Nat.card_congr
    (Equiv.sumCompl fun q : Cp2xCpParam p => q.val.2.2.1 = q.val.2.2.2.1)
  rw [Nat.card_sum, card_param_eq, card_param] at h
  refine Nat.add_left_cancel (h.trans ?_)
  rw [show p ^ 3 = p ^ 2 * (p - 1 + 1) by rw [Nat.sub_add_cancel hp.one_le, pow_succ]]
  ring

/-- Step 11: `e'(C_{p²} × C_p, C_{p²} × C_p) = (2p − 1)p²`. -/
theorem ePrime_Cp2xCp_Cp2xCp (hp : 3 < p) :
    ePrime (Cp2xCp p) (Cp2xCp p) = (2 * p - 1) * p ^ 2 :=
  (Nat.card_eq_of_bijective _ (regSub_Cp2xCp_Cp2xCp_bijective p hp)).symm.trans (card_param_eq p)

/-- Step 11: `e'(M₂, C_{p²} × C_p) = (2p − 1)(p − 1)p²`. -/
theorem ePrime_M2_Cp2xCp (hp : 3 < p) :
    ePrime (M2 p) (Cp2xCp p) = (2 * p - 1) * (p - 1) * p ^ 2 :=
  (Nat.card_eq_of_bijective _ (regSub_M2_Cp2xCp_bijective p hp)).symm.trans (card_param_ne p)

/-- Step 12: `e(C_{p²} × C_p, C_{p²} × C_p) = (2p − 1)p²`. -/
theorem hgs_Cp2xCp_Cp2xCp (hp : 3 < p) :
    hgsCount (Cp2xCp p) (Cp2xCp p) = (2 * (p : ℚ) - 1) * p ^ 2 := by
  rw [hgsCount_self, ePrime_Cp2xCp_Cp2xCp p hp]
  push_cast [Nat.cast_sub (show 1 ≤ 2 * p by omega)]
  rfl

/-- Step 12: `e(M₂, C_{p²} × C_p) = (2p − 1)p²`. -/
theorem hgs_M2_Cp2xCp (hp : 3 < p) :
    hgsCount (M2 p) (Cp2xCp p) = (2 * (p : ℚ) - 1) * p ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  rw [hgsCount, card_mulAut_M2 p (Nat.lt_of_succ_lt hp), card_mulAut_Cp2xCp,
    ePrime_M2_Cp2xCp p hp]
  push_cast [Nat.cast_sub (show 1 ≤ 2 * p by omega), Nat.cast_sub (show 1 ≤ p by omega)]
  field_simp

private theorem isEmpty_regSub (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    IsEmpty (RegSub G (Cp2xCp p)) := by
  refine ⟨fun ⟨H, hreg, ⟨e⟩⟩ => ?_⟩
  obtain ⟨q, rfl⟩ := exists_cp2xCpParam_of_isRegular p hp hreg
  by_cases hq : q.val.2.2.1 = q.val.2.2.2.1
  · exact hN ((cp2xCpSubgroup_iso_Cp2xCp p hp q hq).map e.symm.trans)
  · exact hM ((cp2xCpSubgroup_iso_M2 p hp q hq).map e.symm.trans)

/-- Corollary `cor:eprime`: `e'(G, C_{p²} × C_p) = 0` for every other group `G`. -/
theorem ePrime_eq_zero_Cp2xCp (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    ePrime G (Cp2xCp p) = 0 :=
  ePrime_eq_zero_of_isEmpty (isEmpty_regSub p hp hN hM)

/-- Step 12: `e(G, C_{p²} × C_p) = 0` for every other group `G`. -/
theorem hgsCount_eq_zero_Cp2xCp (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    hgsCount G (Cp2xCp p) = 0 :=
  hgsCount_eq_zero_of_isEmpty (isEmpty_regSub p hp hN hM)

/-- Step 12: `ẽ(G, C_{p²} × C_p) = 0` for every other group `G`. -/
theorem eTilde_eq_zero_Cp2xCp (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hN : ¬ Nonempty (G ≃* Cp2xCp p)) (hM : ¬ Nonempty (G ≃* M2 p)) :
    eTilde G (Cp2xCp p) = 0 :=
  eTilde_eq_zero_of_isEmpty (isEmpty_regSub p hp hN hM)

end SkewBraces.OrderP3
