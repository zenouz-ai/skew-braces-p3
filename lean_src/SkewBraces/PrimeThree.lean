import SkewBraces.TypesM1

set_option linter.style.header false

/-!
# The two corrected Hopf–Galois counts at `p = 3`

For `p = 3`, the regular subgroups of `Hol(M₁)` are the same two families as for `p > 3`,
but elements of `C₃³ ⋊ P` need not have order `3`. Determining which Family I subgroups have
exponent `3` yields `e'(C₃³, M₁) = 51` and `e'(M₁, M₁) = 318`, hence `e(M₁, M₁) = 318` and
`e(C₃³, M₁) = 1326`.
-/

namespace SkewBraces.OrderP3

/-- For `p = 3`, the cube of an element of `C₃³ ⋊ P` is the translation by `x B C ρ`. -/
theorem hol_pow_three (z x y A B C : ZMod 3) :
    (⟨pt 3 z x y, triAut 3 A B C⟩ : Hol (CpCubed 3)) ^ 3 = ⟨pt 3 (x * B * C) 0 0, 1⟩ := by
  rw [hol_triAut_pow]; apply SemidirectProduct.ext
  · have hc2 : ((Nat.choose 3 2 : ℕ) : ZMod 3) = 0 := rfl
    have hc3 : ((Nat.choose 3 3 : ℕ) : ZMod 3) = 1 := rfl
    simp only [ZMod.natCast_self, hc2, hc3, zero_mul, one_mul, add_zero, zero_add]
    exact (pt_inj 3).mpr ⟨by ring, rfl, rfl⟩
  · have hc2 : ((Nat.choose 3 2 : ℕ) : ZMod 3) = 0 := rfl
    simp only [ZMod.natCast_self, hc2, zero_mul, add_zero, triAut_zero]

private noncomputable def famOnePt (q : Cp2xCpParam 3) (x y : ZMod 3) :
    famOne 3 (Nat.lt_succ_self 2) q :=
  ⟨⟨pt 3 0 x y, triAut 3 (lamOne 3 q x y).1 (lamOne 3 q x y).2.1 (lamOne 3 q x y).2.2⟩,
    (mem_famOne 3 (Nat.lt_succ_self 2) q 0 x y _).mpr rfl⟩

private theorem famOne_exp_three_iff (q : Cp2xCpParam 3) :
    (∀ g : famOne 3 (Nat.lt_succ_self 2) q, g ^ 3 = 1) ↔ q.val.2.1 * q.val.2.2.1 = 0 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  let q' : Cp2xCpParam 3 := ⟨(a, b, c, s, t), hbt⟩
  change (∀ g : famOne 3 (Nat.lt_succ_self 2) q', g ^ 3 = 1) ↔ b * c = 0
  refine ⟨fun hexp => ?_, fun hbc ⟨⟨u, α⟩, hg⟩ => ?_⟩
  · have hpow := congrArg (fun g : famOne 3 (Nat.lt_succ_self 2) q' => g.val.left)
      (hexp (famOnePt q' 1 0))
    rw [Subgroup.coe_pow, Subgroup.coe_one, SemidirectProduct.one_left] at hpow
    change ((⟨pt 3 0 1 0, _⟩ : Hol (CpCubed 3)) ^ 3).left = pt 3 0 0 0 at hpow
    rw [hol_pow_three, pt_inj] at hpow
    simpa [q', lamOne] using hpow.1
  · obtain ⟨z, x, y, rfl⟩ := exists_eq_pt 3 u
    obtain rfl := (mem_famOne 3 (Nat.lt_succ_self 2) q' z x y α).mp hg
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, hol_pow_three]
    apply SemidirectProduct.ext
    · change pt 3 (x * (b * x) * (c * x + t * y)) 0 0 = pt 3 0 0 0
      exact (pt_inj 3).mpr ⟨by linear_combination x ^ 3 * hbc + x ^ 2 * y * hbt, rfl, rfl⟩
    · rfl

private theorem famOne_comm_iff (q : Cp2xCpParam 3) :
    (∀ g₁ g₂ : famOne 3 (Nat.lt_succ_self 2) q, g₁ * g₂ = g₂ * g₁) ↔
      q.val.2.2.1 = q.val.2.2.2.1 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  let q' : Cp2xCpParam 3 := ⟨(a, b, c, s, t), hbt⟩
  change (∀ g₁ g₂ : famOne 3 (Nat.lt_succ_self 2) q', g₁ * g₂ = g₂ * g₁) ↔ c = s
  refine ⟨fun hc => ?_, fun hcs ⟨⟨u₁, α₁⟩, h₁⟩ ⟨⟨u₂, α₂⟩, h₂⟩ => ?_⟩
  · have hleft := congrArg (fun g : famOne 3 (Nat.lt_succ_self 2) q' => g.val.left)
      (hc (famOnePt q' 1 0) (famOnePt q' 0 1))
    simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, MonoidHom.id_apply, famOnePt,
      triAut_apply, pt_mul, pt_inj, lamOne, q', mul_one, mul_zero, zero_mul, sub_self, zero_div,
      zero_add, add_zero] at hleft
    exact hleft.1
  · subst hcs
    obtain ⟨z₁, x₁, y₁, rfl⟩ := exists_eq_pt 3 u₁; obtain ⟨z₂, x₂, y₂, rfl⟩ := exists_eq_pt 3 u₂
    obtain rfl := (mem_famOne 3 (Nat.lt_succ_self 2) q' z₁ x₁ y₁ α₁).mp h₁
    obtain rfl := (mem_famOne 3 (Nat.lt_succ_self 2) q' z₂ x₂ y₂ α₂).mp h₂
    apply ((isRegular_iff_bijective _).mp (famOne_isRegular 3 (Nat.lt_succ_self 2) q')).1
    simp only [holAct, map_one, mul_one, Subgroup.coe_mul, SemidirectProduct.mul_left,
      MonoidHom.id_apply, triAut_apply, pt_mul, pt_inj, lamOne, q', sub_self, mul_zero, zero_mul,
      add_zero]
    exact ⟨by ring, by ring, by ring⟩

/-- For `p = 3`, Family I has type `C₃³` iff `c = s, bc = 0` and type `M₁` iff `c ≠ s, bc = 0`. -/
theorem famOne_iso_iff_three (q : Cp2xCpParam 3) :
    (Nonempty (famOne 3 (by decide) q ≃* CpCubed 3) ↔
        q.val.2.2.1 = q.val.2.2.2.1 ∧ q.val.2.1 * q.val.2.2.1 = 0) ∧
      (Nonempty (famOne 3 (by decide) q ≃* M1 3) ↔
        q.val.2.2.1 ≠ q.val.2.2.2.1 ∧ q.val.2.1 * q.val.2.2.1 = 0) := by
  have hcard : Nat.card (famOne 3 (Nat.lt_succ_self 2) q) = 3 ^ 3 :=
    (card_eq_of_isRegular (famOne_isRegular 3 (Nat.lt_succ_self 2) q)).trans (card_CpCubed 3)
  refine ⟨⟨?_, fun ⟨hcs, hbc⟩ => nonempty_mulEquiv_CpCubed 3 hcard
      ((famOne_comm_iff q).mpr hcs) ((famOne_exp_three_iff q).mpr hbc)⟩,
    ⟨?_, fun ⟨hcs, hbc⟩ => nonempty_mulEquiv_M1_of_exponent 3 hcard
      (fun hc => hcs ((famOne_comm_iff q).mp hc)) ((famOne_exp_three_iff q).mpr hbc)⟩⟩
  · rintro ⟨e⟩
    refine ⟨(famOne_comm_iff q).mp fun a b => e.injective (by simp [mul_comm]),
      (famOne_exp_three_iff q).mp fun g => e.injective ?_⟩
    obtain ⟨z, x, y, h⟩ := exists_eq_pt 3 (e g)
    rw [map_pow, map_one, h, point_pow, ZMod.natCast_self]; simp only [zero_mul]; rfl
  · rintro ⟨e⟩
    refine ⟨fun hcs => m1_not_comm 3 fun a b => ?_,
      (famOne_exp_three_iff q).mp fun g => e.injective (by
        rw [map_pow, map_one, m1_pow_prime 3 (Nat.lt_succ_self 2)])⟩
    have hc := congrArg e ((famOne_comm_iff q).mpr hcs (e.symm a) (e.symm b))
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hc

/-- For `p = 3`, every Family II subgroup is isomorphic to `M₁`. -/
theorem famTwo_iso_M1_three (k : (ZMod 3)ˣ) (r q w : ZMod 3) :
    Nonempty (famTwo 3 (by decide) k r q w ≃* M1 3) := by
  have hcard : Nat.card (famTwo 3 (Nat.lt_succ_self 2) k r q w) = 3 ^ 3 :=
    (card_eq_of_isRegular (famTwo_isRegular 3 (Nat.lt_succ_self 2) k r q w)).trans (card_CpCubed 3)
  have hexp : ∀ g : famTwo 3 (Nat.lt_succ_self 2) k r q w, g ^ 3 = 1 := by
    rintro ⟨⟨u, α⟩, hg⟩
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt 3 u
    obtain rfl := (mem_famTwo 3 (Nat.lt_succ_self 2) k r q w z x y α).mp hg
    apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_one, hol_pow_three, mul_zero]; rfl
  refine nonempty_mulEquiv_M1_of_exponent 3 hcard (fun hc => ?_) hexp
  let gρ : famTwo 3 (Nat.lt_succ_self 2) k r q w :=
    ⟨⟨pt 3 1 0 0, triAut 3 (w * 0 + r * lamTwo 3 k r q w 1 0 0) (lamTwo 3 k r q w 1 0 0) 0⟩,
      (mem_famTwo 3 (Nat.lt_succ_self 2) k r q w 1 0 0 _).mpr rfl⟩
  let gσ : famTwo 3 (Nat.lt_succ_self 2) k r q w :=
    ⟨⟨pt 3 0 1 0, triAut 3 (w * 1 + r * lamTwo 3 k r q w 0 1 0) (lamTwo 3 k r q w 0 1 0) 0⟩,
      (mem_famTwo 3 (Nat.lt_succ_self 2) k r q w 0 1 0 _).mpr rfl⟩
  have hleft := congrArg (fun g : famTwo 3 (Nat.lt_succ_self 2) k r q w => g.val.left) (hc gρ gσ)
  simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, MonoidHom.id_apply, gρ, gσ,
    triAut_apply, pt_mul, pt_inj, lamTwo, mul_zero, zero_mul, zero_div, sub_zero, zero_add,
    add_zero, mul_one, one_div] at hleft
  exact inv_ne_zero (Units.ne_zero k) hleft.2.2

private theorem card_at_Z_three (P : Subgroup (Hol (CpCubed 3)) → Prop)
    (hP : ConjInvariant 3 P) (Pred : ZMod 3 → Prop)
    (hQ : ∀ q, P (famOne 3 (Nat.lt_succ_self 2) q) ↔
      Pred (q.val.2.2.2.1 - q.val.2.2.1) ∧ q.val.2.1 * q.val.2.2.1 = 0) :
    Nat.card (AtLine 3 P (lineZ 3)) = 51 * Nat.card {d : ZMod 3 // Pred d} := by
  rw [card_at_Z 3 (Nat.lt_succ_self 2) P hP _ hQ]
  let e₀ : ZMod 3 × ZMod 3 × ZMod 3 × {d : ZMod 3 // Pred d} ≃
      {q : Cp2xCpParam 3 // q.val.2.1 = 0 ∧
        Pred (q.val.2.2.2.1 - q.val.2.2.1) ∧ q.val.2.1 * q.val.2.2.1 = 0} :=
    { toFun := fun (a, c, t, d) =>
        ⟨⟨(a, 0, c, d.val + c, t), zero_mul _⟩, rfl, by simpa using d.prop, zero_mul _⟩
      invFun := fun ⟨⟨⟨a, _, c, s, t⟩, _⟩, _, h, _⟩ => (a, c, t, ⟨s - c, h⟩)
      left_inv := by rintro ⟨a, c, t, d⟩; simp
      right_inv := by rintro ⟨⟨⟨a, b, c, s, t⟩, _⟩, hb, _, _⟩; change b = 0 at hb; subst b; simp }
  let e₁ : {b : ZMod 3 // b ≠ 0} × ZMod 3 × {d : ZMod 3 // Pred d} ≃
      {q : Cp2xCpParam 3 // q.val.2.1 ≠ 0 ∧
        Pred (q.val.2.2.2.1 - q.val.2.2.1) ∧ q.val.2.1 * q.val.2.2.1 = 0} :=
    { toFun := fun (b, a, d) =>
        ⟨⟨(a, b.val, 0, d.val, 0), mul_zero _⟩, b.prop, by simpa using d.prop, mul_zero _⟩
      invFun := fun ⟨⟨⟨a, b, c, s, _⟩, _⟩, hb, h, _⟩ => (⟨b, hb⟩, a, ⟨s - c, h⟩)
      left_inv := by rintro ⟨b, a, d⟩; simp
      right_inv := by
        rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hb, _, hbc⟩
        obtain rfl : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
        obtain rfl : c = 0 := (mul_eq_zero.mp hbc).resolve_left hb
        simp }
  rw [← Nat.card_congr e₀, ← Nat.card_congr e₁, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_prod, card_ne_point, Nat.card_zmod]
  ring

/-- `e'(C₃³, M₁) = 51` for `p = 3`. -/
theorem ePrime_CpCubed_M1_three : ePrime (CpCubed 3) (M1 3) = 51 := by
  obtain ⟨e, _⟩ := exists_regSub_M1_equiv 3 (Nat.lt_succ_self 2) (CpCubed 3); rw [ePrime]
  refine (Nat.card_congr e).trans ((Nat.card_congr (Equiv.subtypeEquivRight fun H =>
    ⟨fun hA => fixesZ_of_iso_CpCubed 3 (Nat.lt_succ_self 2) famTwo_iso_M1_three
        H.property.1 hA H.property.2,
      fun hZ => le_holSubgroup_autM1Lin 3 H.property.1 hZ⟩)).trans ?_)
  change Nat.card (AtLine 3 (fun H => Nonempty (H ≃* CpCubed 3)) (lineZ 3)) = 51
  rw [card_at_Z_three _ (iso_invariant 3) (· = 0) (fun q =>
    (famOne_iso_iff_three q).1.trans (by simp [sub_eq_zero, eq_comm]))]
  have : Unique {d : ZMod 3 // d = 0} := ⟨⟨⟨0, rfl⟩⟩, fun d => Subtype.ext d.prop⟩
  rw [Nat.card_unique, mul_one]

/-- `e'(M₁, M₁) = 318` for `p = 3`. -/
theorem ePrime_M1_M1_three : ePrime (M1 3) (M1 3) = 318 := by
  obtain ⟨e, _⟩ := exists_regSub_M1_equiv 3 (Nat.lt_succ_self 2) (M1 3); classical
  have : Finite (RegSub (M1 3) (CpCubed 3)) := by unfold RegSub; infer_instance
  rw [ePrime, Nat.card_congr e, ← Nat.card_congr (Equiv.sumCompl fun
      H : {H : RegSub (M1 3) (CpCubed 3) // H.val ≤ holSubgroup (autM1Lin 3)} =>
        FixesLine 3 (lineZ 3) H.val.val), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun H : RegSub (M1 3) (CpCubed 3) =>
      FixesLine 3 (lineZ 3) H.val),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun H : RegSub (M1 3) (CpCubed 3) =>
      ¬ FixesLine 3 (lineZ 3) H.val),
    card_M1_not_fixesZ 3 (Nat.lt_succ_self 2) famTwo_iso_M1_three]
  have hZ : Nat.card {H : RegSub (M1 3) (CpCubed 3) //
      H.val ≤ holSubgroup (autM1Lin 3) ∧ FixesLine 3 (lineZ 3) H.val} = 102 := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun H =>
      ⟨And.right, fun hZ => ⟨le_holSubgroup_autM1Lin 3 H.property.1 hZ, hZ⟩⟩)).trans ?_
    change Nat.card (AtLine 3 (fun H => Nonempty (H ≃* M1 3)) (lineZ 3)) = 102
    rw [card_at_Z_three _ (iso_invariant 3) (· ≠ 0) (fun q =>
      (famOne_iso_iff_three q).2.trans (by simp [sub_eq_zero, eq_comm])),
      card_ne_point, Nat.card_zmod]
  rw [hZ]; norm_num

/-- Correction to Thesis Theorem 1.3: `e(M₁, M₁) = 318` for `p = 3` (printed: 317). -/
theorem hgs_M1_M1_three : hgsCount (M1 3) (M1 3) = 318 := by
  rw [hgsCount_self, ePrime_M1_M1_three]
  norm_num

/-- Correction to Thesis Theorem 1.3: `e(C₃³, M₁) = 1326` for `p = 3` (printed: 1300). -/
theorem hgs_CpCubed_M1_three : hgsCount (CpCubed 3) (M1 3) = 1326 := by
  rw [hgsCount, card_mulAut_CpCubed, card_mulAut_M1 3 (by decide), ePrime_CpCubed_M1_three]
  norm_num

end SkewBraces.OrderP3
