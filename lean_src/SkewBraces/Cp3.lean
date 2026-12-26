import SkewBraces.Sylow

/-!
# Regular subgroups and skew braces of type `C_{p³}` (`p > 3`)

Formalises Thesis Section `S7` (Lemma `L1` for `n = 3`) and Section `S13`
(Proposition `P1`, Lemma `L6`, Corollary `C1N` for `n = 3`), by the proof in Section 3 of the paper.
Let `P` be the Sylow `p`-subgroup of `Aut(C_{p³}) ≃* (ℤ/p³ℤ)ˣ`, a cyclic group of order `p²`.
* The regular subgroups of `Hol(C_{p³})` are the `p²` cyclic groups `⟨[1, β]⟩` with `β ∈ P`.
* Two of them are conjugate under `Aut(C_{p³})` exactly when `β` and `β'` have the same order.
* Hence `e' = e = p²` and `ẽ = 3` for `G = C_{p³}`, and there is nothing for any other `G`.
-/

namespace SkewBraces

variable (p : ℕ) [Fact p.Prime]

/-! ### 1. `Aut(C_{p³}) ≃* (ℤ/p³ℤ)ˣ` (Thesis `S7`, `L1`) -/

/-- Multiplication by a unit `u ∈ (ℤ/nℤ)ˣ` as an automorphism of `Multiplicative (ZMod n)`. -/
def zmodUnitAut {n : ℕ} (u : (ZMod n)ˣ) : MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by
    change Multiplicative.ofAdd ((u : ZMod n) * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x +
        (u : ZMod n) * Multiplicative.toAdd y)
    rw [mul_add]

private theorem mulAut_zmod_apply {n : ℕ} [NeZero n] (β : MulAut (Multiplicative (ZMod n)))
    (x : Multiplicative (ZMod n)) :
    Multiplicative.toAdd (β x) =
      Multiplicative.toAdd (β (Multiplicative.ofAdd 1)) * Multiplicative.toAdd x := by
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  conv_lhs => rw [hx]
  rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- `Aut(C_n) ≃* (ℤ/nℤ)ˣ` for `n ≠ 0`. -/
def mulAutZModEquivUnits (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ where
  toFun β :=
    { val := Multiplicative.toAdd (β (Multiplicative.ofAdd 1))
      inv := Multiplicative.toAdd (β.symm (Multiplicative.ofAdd 1))
      val_inv := by
        have h := mulAut_zmod_apply β (β.symm (Multiplicative.ofAdd 1))
        simpa using h.symm
      inv_val := by
        have h := mulAut_zmod_apply β.symm (β (Multiplicative.ofAdd 1))
        simpa using h.symm }
  invFun := zmodUnitAut
  left_inv β := by
    ext x
    change Multiplicative.ofAdd
      (Multiplicative.toAdd (β (Multiplicative.ofAdd 1)) * Multiplicative.toAdd x) = β x
    rw [← mulAut_zmod_apply, ofAdd_toAdd]
  right_inv u := by
    ext
    simp [zmodUnitAut]
  map_mul' β₁ β₂ := by
    ext
    change Multiplicative.toAdd (β₁ (β₂ (Multiplicative.ofAdd 1))) =
      Multiplicative.toAdd (β₁ (Multiplicative.ofAdd 1)) *
        Multiplicative.toAdd (β₂ (Multiplicative.ofAdd 1))
    exact mulAut_zmod_apply β₁ (β₂ (Multiplicative.ofAdd 1))

/-- `Aut(C_{p³}) ≃* (ℤ/p³ℤ)ˣ` (Thesis Section `S7`, Lemma `L1`). -/
def mulAutCp3EquivUnits :
    MulAut (Multiplicative (ZMod (p ^ 3))) ≃* (ZMod (p ^ 3))ˣ :=
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 (Fact.out : p.Prime).ne_zero⟩
  mulAutZModEquivUnits (p ^ 3)

/-- `Aut(C_{p³})` is abelian (Thesis Lemma `L1`). -/
theorem mulAutCp3_comm (α β : MulAut (Multiplicative (ZMod (p ^ 3)))) : α * β = β * α := by
  apply (mulAutCp3EquivUnits p).injective
  rw [map_mul, map_mul, mul_comm]

/-- `|Aut(C_{p³})| = p²(p - 1)` (Thesis Lemma `L1`). -/
theorem card_mulAutCp3 :
    Nat.card (MulAut (Multiplicative (ZMod (p ^ 3)))) = p ^ 2 * (p - 1) := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (mulAutCp3EquivUnits p).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow (Fact.out : p.Prime) (by norm_num)]

/-- `C_{p³}` is a `p`-group. -/
theorem isPGroup_Cp3 : IsPGroup p (Multiplicative (ZMod (p ^ 3))) := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 (Fact.out : p.Prime).ne_zero⟩
  rw [IsPGroup.iff_card]
  exact ⟨3, by simp⟩

private theorem isCyclic_mulAutCp3 (hp : 2 < p) :
    IsCyclic (MulAut (Multiplicative (ZMod (p ^ 3)))) :=
  have := ZMod.isCyclic_units_of_prime_pow p Fact.out hp.ne' 3
  isCyclic_of_surjective _ (mulAutCp3EquivUnits p).symm.surjective

private theorem card_sylow_mulAutCp3 (P : Sylow p (MulAut (Multiplicative (ZMod (p ^ 3))))) :
    Nat.card P = p ^ 2 := by
  have hprime : p.Prime := Fact.out
  have hdvd : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hprime.one_lt)
    (Nat.sub_lt hprime.pos one_pos)
  rw [P.card_eq_multiplicity, card_mulAutCp3, Nat.factorization_mul (pow_ne_zero 2 hprime.ne_zero)
    (Nat.sub_pos_of_lt hprime.one_lt).ne', add_apply, hprime.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hdvd, add_zero]

/-! ### 2. Powers of `[1, β]` -/

/-- The cyclic subgroup `⟨[1, β]⟩` of `Hol(C_{p³})`, with `C_{p³}` written additively. -/
def cp3Cyclic (β : MulAut (Multiplicative (ZMod (p ^ 3)))) :
    Subgroup (Hol (Multiplicative (ZMod (p ^ 3)))) :=
  Subgroup.zpowers ⟨Multiplicative.ofAdd 1, β⟩

omit [Fact p.Prime] in
/-- For `b ≡ 1 (mod p)` with `b > 1`, the numbers `1 + b + ⋯ + b^(k-1)` and `k` are divisible by the
same powers of `p`. This is the lifting-the-exponent lemma. -/
private theorem pow_dvd_geom_sum_iff (hp : p.Prime) (hp2 : 2 < p) {b : ℕ} (hb : 1 < b)
    (hb1 : p ∣ b - 1) (m k : ℕ) : p ^ m ∣ ∑ i ∈ Finset.range k, b ^ i ↔ p ^ m ∣ k := by
  have hpb : ¬ p ∣ b := fun h =>
    hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_sub_iff_right hb.le h).mp hb1))
  have hlte := Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hp2.ne') hb1 hpb k
  have hfin : emultiplicity p (b - 1) ≠ ⊤ := finiteMultiplicity_iff_emultiplicity_ne_top.mp
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.sub_pos_of_lt hb⟩)
  have hgeom : b ^ k - 1 = (b - 1) * ∑ i ∈ Finset.range k, b ^ i := by
    zify [hb.le, Nat.one_le_pow k b (by omega)]
    exact (mul_geom_sum (b : ℤ) k).symm
  rw [one_pow, hgeom, emultiplicity_mul hp.prime] at hlte
  have heq : emultiplicity p (∑ i ∈ Finset.range k, b ^ i) = emultiplicity p k :=
    (ENat.add_right_injective_of_ne_top hfin) hlte
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, heq]

/-- Formula (3.1) of the paper: `[1, β]^k = [s, β^k]`, where `s` represents
`s_k(β) = 1 + β + ⋯ + β^(k-1)`. The same powers of `p` divide `s` and `k` when `β ∈ P`. -/
private theorem exists_pow_eq (hp : 3 < p) (P : Sylow p (MulAut (Multiplicative (ZMod (p ^ 3)))))
    {β : MulAut (Multiplicative (ZMod (p ^ 3)))} (hβ : β ∈ P) (k : ℕ) :
    ∃ s : ℕ, (∀ m, p ^ m ∣ s ↔ p ^ m ∣ k) ∧
      (⟨Multiplicative.ofAdd 1, β⟩ : Hol (Multiplicative (ZMod (p ^ 3)))) ^ k =
        ⟨Multiplicative.ofAdd (s : ZMod (p ^ 3)), β ^ k⟩ := by
  have hprime : p.Prime := Fact.out
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hprime.ne_zero⟩
  -- Lift `β` to an integer `b > 1`.
  set u := mulAutCp3EquivUnits p β with hu
  set b := (u : ZMod (p ^ 3)).val + p ^ 3 with hb
  have hbu : (b : ZMod (p ^ 3)) = u := by simp [hb]
  have hb1 : 1 < b := (Nat.one_lt_pow three_ne_zero hprime.one_lt).trans_le (Nat.le_add_left _ _)
  -- `β` has `p`-power order, so `b ≡ 1 (mod p)`.
  have hbp : p ∣ b - 1 := by
    obtain ⟨n, hn⟩ := P.isPGroup ⟨β, hβ⟩
    have hun : (b : ZMod (p ^ 3)) ^ p ^ n = 1 := by
      rw [hbu, ← Units.val_pow_eq_pow_val, hu, ← map_pow,
        show β ^ p ^ n = 1 from congrArg Subtype.val hn]
      simp
    have := congrArg (ZMod.castHom (dvd_pow_self p three_ne_zero) (ZMod p)) hun
    rw [map_pow, map_natCast, map_one, ZMod.pow_card_pow] at this
    exact (Nat.modEq_iff_dvd' hb1.le).mp ((ZMod.natCast_eq_natCast_iff 1 b p).mp (by simp [this]))
  have hpow (i : ℕ) : (β ^ i) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd ((b : ZMod (p ^ 3)) ^ i) := by
    rw [hbu, ← Units.val_pow_eq_pow_val, hu, ← map_pow]
    rfl
  refine ⟨∑ i ∈ Finset.range k, b ^ i,
    fun m => pow_dvd_geom_sum_iff p hprime (by omega) hb1 hbp m k, ?_⟩
  apply SemidirectProduct.ext
  · rw [hol_pow_left]
    simp [hpow, ofAdd_sum]
  · exact map_pow SemidirectProduct.rightHom _ k

/-! ### 3. The regular subgroups are the groups `⟨[1, β]⟩` with `β ∈ P` (Thesis `L6`) -/

section Sylow

variable (hp : 3 < p) (P : Sylow p (MulAut (Multiplicative (ZMod (p ^ 3)))))
  {β β' : MulAut (Multiplicative (ZMod (p ^ 3)))}
include hp

private theorem pow_fixes_one_iff (hβ : β ∈ P) (k : ℕ) :
    holAct ((⟨Multiplicative.ofAdd 1, β⟩ : Hol (Multiplicative (ZMod (p ^ 3)))) ^ k) 1 = 1 ↔
      p ^ 3 ∣ k := by
  obtain ⟨s, hs, hk⟩ := exists_pow_eq p hp P hβ k
  rw [hk, ← hs, ← ZMod.natCast_eq_zero_iff]
  simp [holAct]

private theorem card_cp3Cyclic (hβ : β ∈ P) : Nat.card (cp3Cyclic p β) = p ^ 3 := by
  rw [cp3Cyclic, Nat.card_zpowers]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_)
    ((pow_fixes_one_iff p hp P hβ _).mp (by rw [pow_orderOf_eq_one, holAct_one]))
  obtain ⟨s, hs, hk⟩ := exists_pow_eq p hp P hβ (p ^ 3)
  have hβ1 : β ^ p ^ 3 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact ((P.orderOf_dvd_natCard hβ).trans (card_sylow_mulAutCp3 p P).dvd).trans
      (pow_dvd_pow p (by norm_num))
  rw [hk, hβ1, (ZMod.natCast_eq_zero_iff s _).mpr ((hs 3).mpr dvd_rfl)]
  rfl

private theorem isRegular_cp3Cyclic (hβ : β ∈ P) : IsRegular (cp3Cyclic p β) := by
  rw [isRegular_iff_bijective, Nat.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy => ?_, by simp [card_cp3Cyclic p hp P hβ]⟩
  -- If `x • 1 = y • 1`, then `y⁻¹ x` is a power of `[1, β]` that fixes `1`.
  obtain ⟨k, hk : _ ^ k = _⟩ := mem_powers_iff_mem_zpowers.mpr (y⁻¹ * x).property
  change holAct x.val 1 = holAct y.val 1 at hxy
  have hfix : holAct (y⁻¹ * x).val 1 = 1 := by
    rw [Subgroup.coe_mul, holAct_mul, hxy, ← holAct_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, holAct_one]
  rw [← hk] at hfix
  have hdvd := (pow_fixes_one_iff p hp P hβ k).mp hfix
  rw [← card_cp3Cyclic p hp P hβ, cp3Cyclic, Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one] at hdvd
  exact (inv_mul_eq_one.mp (Subtype.ext (hk.symm.trans hdvd))).symm

/-- A regular subgroup containing `[1, β]` is `⟨[1, β]⟩`, since both have order `p³`. -/
private theorem eq_cp3Cyclic (hβ : β ∈ P) {H : Subgroup (Hol (Multiplicative (ZMod (p ^ 3))))}
    (hreg : IsRegular H) (hmem : ⟨Multiplicative.ofAdd 1, β⟩ ∈ H) : H = cp3Cyclic p β :=
  (Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr hmem) (by
    rw [card_eq_of_isRegular hreg, ← card_eq_of_isRegular (isRegular_cp3Cyclic p hp P hβ)]
    rfl)).symm

/-- Every regular subgroup of `Hol(C_{p³})` is `⟨[1, β]⟩` for some `β ∈ P` (Thesis `L6`). -/
theorem exists_eq_cp3Cyclic {H : Subgroup (Hol (Multiplicative (ZMod (p ^ 3))))}
    (hreg : IsRegular H) : ∃ β ∈ P, H = cp3Cyclic p β := by
  have hnormal : P.toSubgroup.Normal :=
    ⟨fun n hn g => by rwa [mulAutCp3_comm p g n, mul_inv_cancel_right]⟩
  obtain ⟨⟨⟨v, β⟩, hh⟩, hv, -⟩ := hreg 1 (Multiplicative.ofAdd 1)
  obtain rfl : v = Multiplicative.ofAdd 1 := by simpa [holAct] using hv
  have hβ : β ∈ P := le_holSubgroup_of_normal (isPGroup_Cp3 p) P hnormal hreg hh
  exact ⟨β, hβ, eq_cp3Cyclic p hp P hβ hreg hh⟩

private theorem cp3Cyclic_injOn (hβ : β ∈ P) (h : cp3Cyclic p β = cp3Cyclic p β') : β = β' := by
  have hmem : ⟨Multiplicative.ofAdd 1, β'⟩ ∈ cp3Cyclic p β := h ▸ Subgroup.mem_zpowers _
  have := (isRegular_cp3Cyclic p hp P hβ 1 (Multiplicative.ofAdd 1)).unique
    (y₁ := ⟨_, Subgroup.mem_zpowers _⟩) (y₂ := ⟨_, hmem⟩) (by simp [holAct]) (by simp [holAct])
  exact congrArg SemidirectProduct.right (congrArg Subtype.val this)

private theorem nonempty_cp3Cyclic_mulEquiv (hβ : β ∈ P) :
    Nonempty (cp3Cyclic p β ≃* Multiplicative (ZMod (p ^ 3))) :=
  have : IsCyclic (cp3Cyclic p β) := by unfold cp3Cyclic; infer_instance
  ⟨mulEquivOfCyclicCardEq (card_eq_of_isRegular (isRegular_cp3Cyclic p hp P hβ))⟩

/-- The regular subgroups of `Hol(C_{p³})` correspond to the elements of `P`. -/
private noncomputable def sylowEquivRegSub :
    P ≃ RegSub (Multiplicative (ZMod (p ^ 3))) (Multiplicative (ZMod (p ^ 3))) :=
  Equiv.ofBijective
    (fun β => ⟨cp3Cyclic p β, isRegular_cp3Cyclic p hp P β.property,
      nonempty_cp3Cyclic_mulEquiv p hp P β.property⟩)
    ⟨fun β _ h => Subtype.ext (cp3Cyclic_injOn p hp P β.property (congrArg Subtype.val h)), fun H =>
      let ⟨β, hβ, h⟩ := exists_eq_cp3Cyclic p hp P H.property.1
      ⟨⟨β, hβ⟩, Subtype.ext h.symm⟩⟩

/-! ### 4. Orbits correspond to subgroups of `P` (Thesis `L6`, `P1`) -/

omit hp in
private theorem mem_zpowers_of_autConj
    (h : AutConj (Multiplicative (ZMod (p ^ 3))) (cp3Cyclic p β) (cp3Cyclic p β')) :
    β' ∈ Subgroup.zpowers β := by
  obtain ⟨μ, hμ⟩ := h
  have hmem : ⟨Multiplicative.ofAdd 1, β'⟩ ∈ cp3Cyclic p β' := Subgroup.mem_zpowers _
  rw [hμ] at hmem
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hmem
  refine ⟨k, ?_⟩
  have h := congrArg SemidirectProduct.rightHom hk
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, map_zpow,
    SemidirectProduct.rightHom_inr, SemidirectProduct.rightHom_eq_right,
    mulAutCp3_comm p μ, mul_inv_cancel_right] using h

/-- `⟨[1, β]⟩` and `⟨[1, β']⟩` are conjugate under `Aut(C_{p³})` exactly when `β` and `β'` have the
same order, that is, when they generate the same subgroup of the cyclic group `P`. -/
theorem autConj_cp3Cyclic_iff (hβ : β ∈ P) (hβ' : β' ∈ P) :
    AutConj (Multiplicative (ZMod (p ^ 3))) (cp3Cyclic p β) (cp3Cyclic p β') ↔
      orderOf β = orderOf β' := by
  have := isCyclic_mulAutCp3 p (by omega)
  constructor
  · intro h
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, le_antisymm
      (Subgroup.zpowers_le.mpr (mem_zpowers_of_autConj p (equivalence_autConj.symm h)))
      (Subgroup.zpowers_le.mpr (mem_zpowers_of_autConj p h))]
  · intro h
    have hz : Subgroup.zpowers β = Subgroup.zpowers β' :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, h])
    obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr
      (hz ▸ Subgroup.mem_zpowers β')
    change orderOf β = orderOf (β ^ k) at h
    change AutConj _ _ (cp3Cyclic p (β ^ k))
    by_cases hβ1 : β = 1
    · subst hβ1
      rw [one_pow]
      exact equivalence_autConj.refl _
    -- `β^k` generates `⟨β⟩`, so `p ∤ k`. Hence `s_k(β)` is a unit, and its inverse conjugates.
    have hk : ¬ p ∣ k := by
      intro hdvd
      obtain ⟨n, hn⟩ := P.isPGroup.exists_orderOf_eq_pow ⟨β, hβ⟩
      have hpβ : p ∣ orderOf β := by
        rw [← Subgroup.orderOf_mk β hβ, hn]
        refine dvd_pow_self p fun h0 => hβ1 (orderOf_eq_one_iff.mp ?_)
        rw [← Subgroup.orderOf_mk β hβ, hn, h0, pow_zero]
      rw [orderOf_pow] at h
      exact (Nat.div_lt_self (orderOf_pos β) ((Fact.out : p.Prime).one_lt.trans_le
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (orderOf_pos β))
          (Nat.dvd_gcd hpβ hdvd)))).ne' h
    obtain ⟨s, hs, hpow⟩ := exists_pow_eq p hp P hβ k
    have hcop : Nat.Coprime s (p ^ 3) := Nat.Coprime.pow_right 3
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (by simpa using (hs 1).not.mpr (by simpa using hk))).symm)
    let μ : MulAut (Multiplicative (ZMod (p ^ 3))) := zmodUnitAut (ZMod.unitOfCoprime s hcop)⁻¹
    have hμ : μ (Multiplicative.ofAdd (s : ZMod (p ^ 3))) = Multiplicative.ofAdd 1 := by
      simp only [μ, zmodUnitAut]
      exact congrArg Multiplicative.ofAdd (Units.inv_mul (ZMod.unitOfCoprime s hcop))
    refine ⟨μ, (eq_cp3Cyclic p hp P hβ' (isRegular_map_autConjHom μ
      (isRegular_cp3Cyclic p hp P hβ)) ⟨_, ⟨k, rfl⟩, ?_⟩).symm⟩
    change autConjHom μ (_ ^ k) = _
    rw [hpow, autConjHom_apply, mulAutCp3_comm p μ, mul_inv_cancel_right, hμ]

end Sylow

/-! ### 5. The counts for `G = C_{p³}` (Thesis `P1`, `L6`, `C1N`) -/

/-- `e'(C_{p³}, C_{p³}) = p²` (Thesis Lemma `L6`). -/
theorem ePrime_Cp3_Cp3 (hp : 3 < p) :
    ePrime (Multiplicative (ZMod (p ^ 3))) (Multiplicative (ZMod (p ^ 3))) = p ^ 2 := by
  rw [ePrime, ← Nat.card_congr (sylowEquivRegSub p hp default), card_sylow_mulAutCp3]

/-- `hgsCount (C_{p³}) (C_{p³}) = p²` (Thesis Proposition `P1`, Corollary `C1N`). -/
theorem hgsCount_Cp3_Cp3 (hp : 3 < p) :
    hgsCount (Multiplicative (ZMod (p ^ 3))) (Multiplicative (ZMod (p ^ 3))) = (p : ℚ) ^ 2 := by
  rw [hgsCount_self, ePrime_Cp3_Cp3 p hp, Nat.cast_pow]

/-- `eTilde (C_{p³}) (C_{p³}) = 3` (Thesis Lemma `L6`, Proposition `P1`): the orbits correspond to
the divisors of `|P| = p²`. -/
theorem eTilde_Cp3_Cp3_eq (hp : 3 < p) :
    eTilde (Multiplicative (ZMod (p ^ 3))) (Multiplicative (ZMod (p ^ 3))) = 3 := by
  let P : Sylow p (MulAut (Multiplicative (ZMod (p ^ 3)))) := default
  have := isCyclic_mulAutCp3 p (by omega)
  let order (β : P) : (p ^ 2).divisors := ⟨orderOf β, Nat.mem_divisors.mpr
    ⟨card_sylow_mulAutCp3 p P ▸ orderOf_dvd_natCard β, pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩⟩
  have hsurj : Function.Surjective order := by
    rintro ⟨d, hd⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
    have hdvd := (Nat.mem_divisors.mp hd).1
    rw [← card_sylow_mulAutCp3 p P, ← hg] at hdvd
    exact ⟨g ^ (orderOf g / d), Subtype.ext (orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd)⟩
  rw [eTilde_eq_card_of_param (sylowEquivRegSub p hp P) order hsurj fun β β' =>
    (autConj_cp3Cyclic_iff p hp P β.property β'.property).trans (by simp [order, Subtype.ext_iff])]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.divisors_prime_pow Fact.out, Finset.card_map,
    Finset.card_range]

/-! ### 6. Zero entries for `G ≇ C_{p³}` (Thesis Proposition `P1`, Lemma `L6`) -/

/-- For `p > 3`, if `G ≇ C_{p³}`, then `Hol(C_{p³})` has no regular subgroup isomorphic to `G`
(Thesis Proposition `P1`, Lemma `L6`). -/
theorem isEmpty_regSub_Cp3 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hG : IsEmpty (G ≃* Multiplicative (ZMod (p ^ 3)))) :
    IsEmpty (RegSub G (Multiplicative (ZMod (p ^ 3)))) := by
  refine ⟨fun ⟨H, hreg, ⟨e⟩⟩ => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := exists_eq_cp3Cyclic p hp default hreg
  obtain ⟨e'⟩ := nonempty_cp3Cyclic_mulEquiv p hp default hβ
  exact hG.false (e.symm.trans e')

/-- For `p > 3` and `G ≇ C_{p³}`, `e'(G, C_{p³}) = 0` (Thesis Proposition `P1`). -/
theorem ePrime_eq_zero_Cp3 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hG : IsEmpty (G ≃* Multiplicative (ZMod (p ^ 3)))) :
    ePrime G (Multiplicative (ZMod (p ^ 3))) = 0 :=
  ePrime_eq_zero_of_isEmpty (isEmpty_regSub_Cp3 p hp hG)

/-- For `p > 3` and `G ≇ C_{p³}`, `ẽ(G, C_{p³}) = 0` (Thesis Proposition `P1`). -/
theorem eTilde_eq_zero_Cp3 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hG : IsEmpty (G ≃* Multiplicative (ZMod (p ^ 3)))) :
    eTilde G (Multiplicative (ZMod (p ^ 3))) = 0 :=
  eTilde_eq_zero_of_isEmpty (isEmpty_regSub_Cp3 p hp hG)

/-- For `p > 3` and `G ≇ C_{p³}`, `hgsCount G C_{p³} = 0` (Thesis Proposition `P1`). -/
theorem hgsCount_eq_zero_Cp3 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hG : IsEmpty (G ≃* Multiplicative (ZMod (p ^ 3)))) :
    hgsCount G (Multiplicative (ZMod (p ^ 3))) = 0 :=
  hgsCount_eq_zero_of_isEmpty (isEmpty_regSub_Cp3 p hp hG)

end SkewBraces
