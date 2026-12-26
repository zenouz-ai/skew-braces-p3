import SkewBraces.TheoremB

set_option linter.style.header false

/-!
# The factor in the formula for Hopf–Galois structures (Proposition `prop:fibre`)

Let `A` be abelian of odd order. A form `ω ∈ Ω` gives the group `A_ω` with the sum `a + b + ω(a, b)`. Pairs of a form `ω`
and an isomorphism `A_ω ≅ P` are the same as isomorphisms from `A` to the abelian group that Baer's trick makes from `P`.
So `|Ω| |Aut P| = |Aut A|`. With the duality this gives `e'(P, A) = |Ω| e'(A, P)`.
-/

open scoped commutatorElement
open SkewBraces.OrderP3

noncomputable section
namespace SkewBraces
open SkewBrace

/-- The set `Ω` of all non-zero maps `ω : A × A → A` that are additive in each variable, with `ω(a, a) = 0` and
`ω(ω(a, b), c) = 0`. -/
def altForms (A : Type*) [CommGroup A] : Set (A → A → A) :=
  {ω | ω ≠ 1 ∧ (∀ a b c, ω (a * b) c = ω a c * ω b c) ∧ (∀ a b c, ω a (b * c) = ω a b * ω a c) ∧
    (∀ a, ω a a = 1) ∧ ∀ a b c, ω (ω a b) c = 1}

/-- The skew brace on `G` with `⊙ = ⊕`. -/
def trivialBrace (G : Type*) [Group G] : SkewBrace G where
  circ a b := a * b
  circOne := 1
  circInv a := a⁻¹
  circ_assoc := mul_assoc
  one_circ := one_mul
  circ_one := mul_one
  inv_circ := inv_mul_cancel
  brace a b c := by simp [mul_assoc]

theorem lambdaFun_trivialBrace {G : Type*} [Group G] (a b : G) : (trivialBrace G).lambdaFun a b = b :=
  inv_mul_cancel_left a b

theorem mem_annihilator_trivialBrace {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) :
    z ∈ (trivialBrace G).annihilator :=
  ⟨hz, MulEquiv.ext (lambdaFun_trivialBrace z), fun a => lambdaFun_trivialBrace a z⟩

section Baer
variable {A P : Type*} [CommGroup A] [Group P]

/-- An element of `Ω` as a form of the trivial skew brace on `A`. Its group `A_ω` is `Twist (altForm ω)`. -/
def altForm (ω : altForms A) : TwistForm (trivialBrace A) where
  toFun := ω.val
  mem_annihilator _ _ := mem_annihilator_trivialBrace (Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _)
  map_mul_left := ω.2.2.1
  map_mul_right := ω.2.2.2.1
  map_self := ω.2.2.2.2.1
  map_map := ω.2.2.2.2.2
  map_lambda a u v := by rw [lambdaFun_trivialBrace, lambdaFun_trivialBrace]

/-- The group `A_ω` is not abelian. -/
theorem altForm_not_comm (hodd : Odd (Nat.card A)) (ω : altForms A) :
    ¬ ∀ u v : Twist (altForm ω), u * v = v * u := fun h =>
  ω.2.1 <| congrArg TwistForm.toFun <|
    TwistForm.eq_of_mul_comm (ω₂ := 1) hodd h (twist_one_mul_comm_iff.mpr mul_comm)

/-- The abelian group with the sum `a + b - ½[a, b]`, for a group `P` in which commutators are central (Baer). -/
abbrev baerForm (hP : ∀ a b : P, ⁅a, b⁆ ∈ Subgroup.center P) : TwistForm (trivialBrace P) :=
  commForm (trivialBrace P) fun a b => mem_annihilator_trivialBrace (hP a b)

/-- An isomorphism `A_ω → P` is also an isomorphism from `A` to the abelian group of `P`. -/
private theorem baer_map_mul (hP : ∀ a b : P, ⁅a, b⁆ ∈ Subgroup.center P) (hodd : Odd (Nat.card P)) (ω : altForms A)
    (e : Twist (altForm ω) ≃* P) (a b : A) :
    (⟨e ⟨a * b⟩⟩ : Twist (baerForm hP)) = ⟨e ⟨a⟩⟩ * ⟨e ⟨b⟩⟩ := by
  have h0 (x a b : A) : ω.val x (ω.val a b) = 1 :=
    ((altForm ω).antisymm _ _).trans ((congrArg _ (ω.2.2.2.2.2 a b x)).trans inv_one)
  have h1 (a b : A) : e ⟨a⟩ * e ⟨b⟩ = e ⟨a * b⟩ * e ⟨ω.val a b⟩ := by
    rw [← map_mul, ← map_mul]
    refine congrArg e (Twist.ext ?_)
    change a * b * ω.val a b = a * b * ω.val a b * ω.val (a * b) (ω.val a b)
    rw [h0, mul_one]
  let z := e ⟨ω.val a b⟩
  have hz : e ⟨a * b⟩ * z = z * e ⟨a * b⟩ := by
    rw [← map_mul, ← map_mul]
    refine congrArg e (Twist.ext ?_)
    change a * b * ω.val a b * ω.val (a * b) (ω.val a b) = ω.val a b * (a * b) * ω.val (ω.val a b) (a * b)
    rw [h0, ω.2.2.2.2.2, mul_comm (a * b)]
  have hba : e ⟨b⟩ * e ⟨a⟩ = e ⟨a * b⟩ * z⁻¹ := by
    rw [h1, mul_comm b a, ← map_inv]
    exact congrArg (fun x => e ⟨a * b⟩ * e ⟨x⟩) ((altForm ω).antisymm b a)
  have h2 : ⁅e ⟨a⟩, e ⟨b⟩⁆ = z * z := by
    rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, h1, hba, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ z z, mul_inv_eq_iff_eq_mul,
      ← mul_assoc, hz, mul_assoc, hz, mul_assoc]
  have h3 : half ⁅e ⟨a⟩, e ⟨b⟩⁆ = z := by
    rw [h2, half, (Commute.refl z).mul_pow]; exact half_mul_half hodd z
  refine Twist.ext (?_ : e ⟨a * b⟩ = e ⟨a⟩ * e ⟨b⟩ * (half ⁅e ⟨a⟩, e ⟨b⟩⁆)⁻¹)
  rw [h3, h1, mul_inv_cancel_right]

private def precomp {G H K : Type*} [Group G] [Group H] [Group K] (i : G ≃* H) : (G ≃* K) ≃ (H ≃* K) where
  toFun := i.symm.trans
  invFun := i.trans
  left_inv f := by ext; simp
  right_inv f := by ext; simp

/-- `|Ω| |Aut P| = |Aut A|`, if `A_ω ≅ P` for all `ω ∈ Ω` and the abelian group of `P` is `A`. -/
theorem card_altForms_mul (hP : ∀ a b : P, ⁅a, b⁆ ∈ Subgroup.center P)
    (hodd : Odd (Nat.card P)) (hnc : ¬ ∀ a b : P, a * b = b * a) (hA : Nonempty (A ≃* Twist (baerForm hP)))
    (hω : ∀ ω : altForms A, Nonempty (Twist (altForm ω) ≃* P)) :
    Nat.card (altForms A) * Nat.card (MulAut P) = Nat.card (MulAut A) := by
  obtain ⟨i⟩ := hA
  let F : (Σ ω : altForms A, Twist (altForm ω) ≃* P) → (A ≃* Twist (baerForm hP)) := fun ⟨ω, e⟩ =>
    { toFun := fun a => ⟨e ⟨a⟩⟩
      invFun := fun u => (e.symm u.val).val
      left_inv := fun a => by simp
      right_inv := fun u => Twist.ext (e.apply_symm_apply u.val)
      map_mul' := baer_map_mul hP hodd ω e }
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨ω, e⟩ ⟨ω', e'⟩ h
      have hee (a : A) : e ⟨a⟩ = e' ⟨a⟩ := congrArg Twist.val (DFunLike.congr_fun h a)
      obtain rfl : ω = ω' := Subtype.ext <| funext₂ fun a b => by
        have h1 : e ⟨a * b * ω.val a b⟩ = e ⟨a * b * ω'.val a b⟩ := by
          rw [hee (a * b * ω'.val a b)]
          exact (map_mul e ⟨a⟩ ⟨b⟩).trans ((congrArg₂ _ (hee a) (hee b)).trans (map_mul e' ⟨a⟩ ⟨b⟩).symm)
        exact mul_left_cancel (congrArg Twist.val (e.injective h1))
      obtain rfl : e = e' := MulEquiv.ext fun u => hee u.val
      rfl
    · intro f
      -- `P` is the twist of its abelian group by `½[x, y]`. We move this form to `A`.
      let ν := (baerForm hP).neg
      have hν : ν.toFun ≠ 1 := fun h => hnc fun x y => by
        have h1 : half ⁅x, y⁆ = 1 := (inv_inv _).symm.trans (congrArg Twist.val (congrFun₂ h ⟨x⟩ ⟨y⟩))
        exact commutatorElement_eq_one_iff_mul_comm.mp ((half_mul_half hodd _).symm.trans (by rw [h1, one_mul]))
      let ω : altForms A := ⟨fun a b => f.symm (ν.toFun (f a) (f b)), fun h => hν <| funext₂ fun u v => by
          simpa using congrFun₂ h (f.symm u) (f.symm v),
        fun a b c => by beta_reduce; rw [map_mul, ν.map_mul_left, map_mul],
        fun a b c => by beta_reduce; rw [map_mul, ν.map_mul_right, map_mul],
        fun a => by beta_reduce; rw [ν.map_self, map_one],
        fun a b c => by beta_reduce; rw [f.apply_symm_apply, ν.map_map, map_one]⟩
      refine ⟨⟨ω, { toFun := fun u => (f u.val).val
                    invFun := fun x => ⟨f.symm ⟨x⟩⟩
                    left_inv := fun u => Twist.ext (f.symm_apply_apply u.val)
                    right_inv := fun x => congrArg Twist.val (f.apply_symm_apply ⟨x⟩)
                    map_mul' := fun u v => ?_ }⟩, MulEquiv.ext fun _ => rfl⟩
      change (f (u.val * v.val * f.symm (ν.toFun (f u.val) (f v.val)))).val = _
      rw [map_mul, map_mul, f.apply_symm_apply]
      exact congrArg (fun x => x.val.val) ((baerForm hP).negIso.map_mul' (f u.val).val (f v.val).val).symm
  calc Nat.card (altForms A) * Nat.card (MulAut P)
      = Nat.card (Σ ω : altForms A, Twist (altForm ω) ≃* P) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr ((Equiv.sigmaEquivProd _ _).symm.trans
          (Equiv.sigmaCongrRight fun ω => (precomp (hω ω).some).symm))
    _ = Nat.card (MulAut (Twist (baerForm hP))) :=
        Nat.card_congr ((Equiv.ofBijective F hF).trans (precomp i))
    _ = Nat.card (MulAut A) := Nat.card_congr (MulAut.congr i.symm).toEquiv

end Baer

/-! ### Order `p³` -/

section OrderP3
variable {p : ℕ} [Fact p.Prime]

/-- By the duality, `|Aut P| e'(P, A) = |Aut A| e'(A, P)`. -/
private theorem card_mulAut_mul_ePrime (hp : 3 < p) {A P : Type} [Group A] [Group P] [Finite A] [Finite P]
    (hA : Nat.card A = p ^ 3) (hP : Nat.card P = p ^ 3) (hne : IsEmpty (P ≃* A)) :
    Nat.card (MulAut P) * ePrime P A = Nat.card (MulAut A) * ePrime A P := by
  have hne' : IsEmpty (A ≃* P) := ⟨fun e => hne.false e.symm⟩
  have h := hgsCount_eq_of_hasDuals (G := P) (N := A) (IsPGroup.of_card hP) (IsPGroup.of_card hA)
    (odd_p3 hp hP) (odd_p3 hp hA)
    (fun S => oneComm_p3 hp hA ⟨fun e => hne.false (S.2.some.symm.trans e)⟩)
    (fun S => oneComm_p3 hp hP ⟨fun e => hne'.false (S.2.some.symm.trans e)⟩)
    (hasDuals_p3 hp hA hne) (hasDuals_p3 hp hP hne')
  have h1 : (Nat.card (MulAut A) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h2 : (Nat.card (MulAut P) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [hgsCount, hgsCount, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2] at h
  exact_mod_cast h

/-- The first formula of Proposition `prop:fibre` follows from `|Ω| |Aut P| = |Aut A|`. -/
private theorem ePrime_eq_of_card (hp : 3 < p) {A P : Type} [CommGroup A] [Group P] [Finite A] [Finite P]
    (hA : Nat.card A = p ^ 3) (hP : Nat.card P = p ^ 3) (hnc : ¬ ∀ a b : P, a * b = b * a)
    (h : Nat.card (altForms A) * Nat.card (MulAut P) = Nat.card (MulAut A)) :
    ePrime P A = Nat.card (altForms A) * ePrime A P := by
  have h1 := card_mulAut_mul_ePrime hp hA hP
    ⟨fun e => hnc (mul_comm_of_surjective e.symm.surjective e.symm.map_mul mul_comm)⟩
  refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := MulAut P)) (h1.trans ?_)
  rw [← h]; ring

/-- `|Ω| |Aut M₁| = |Aut C_p³|`. -/
private theorem card_altForms_CpCubed_mul (hp : 2 < p) :
    Nat.card (altForms (CpCubed p)) * Nat.card (MulAut (M1 p)) = Nat.card (MulAut (CpCubed p)) := by
  have hodd {G : Type} (h : Nat.card G = p ^ 3) : Odd (Nat.card G) :=
    h ▸ ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have hP (a b : M1 p) : ⁅a, b⁆ ∈ Subgroup.center (M1 p) := commutator_mem_center p (card_M1 p) a b
  refine card_altForms_mul hP (hodd (card_M1 p)) (m1_not_comm p) ?_ fun ω => ?_
  · refine (nonempty_mulEquiv_CpCubed p ((card_twistElem _).trans (card_M1 p))
      (commForm_mul_comm _ (hodd (card_M1 p))) fun u => Twist.ext ?_).map MulEquiv.symm
    rw [twist_pow_val]; exact m1_pow_prime p hp _
  · refine nonempty_mulEquiv_M1_of_exponent p ((card_twistElem _).trans (card_CpCubed p))
      (altForm_not_comm (hodd (card_CpCubed p)) ω) fun u => Twist.ext ?_
    rw [twist_pow_val]
    exact ((isType_inv hp (t := .cpCubed) ⟨MulEquiv.refl _⟩ (by decide)).2.mpr (.inl rfl)) _

/-- `|Ω| |Aut M₂| = |Aut (C_{p²} × C_p)|`. -/
private theorem card_altForms_Cp2xCp_mul (hp : 2 < p) :
    Nat.card (altForms (Cp2xCp p)) * Nat.card (MulAut (M2 p)) = Nat.card (MulAut (Cp2xCp p)) := by
  have hodd {G : Type} (h : Nat.card G = p ^ 3) : Odd (Nat.card G) :=
    h ▸ ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have hP (a b : M2 p) : ⁅a, b⁆ ∈ Subgroup.center (M2 p) := commutator_mem_center p (card_M2 p) a b
  have hA := isType_inv hp (t := .cp2xCp) (G := Cp2xCp p) ⟨MulEquiv.refl _⟩ (by decide)
  have hM := isType_inv hp (t := .m2) (G := M2 p) ⟨MulEquiv.refl _⟩ (by decide)
  have hpow {G : Type} [Group G] {S : SkewBrace G} (ω : TwistForm S) (h : ∀ u : Twist ω, u ^ p = 1) (x : G) :
      x ^ p = 1 := (twist_pow_val ω ⟨x⟩ p).symm.trans (congrArg Twist.val (h _))
  refine card_altForms_mul hP (hodd (card_M2 p)) (m2_not_comm p) ?_ fun ω => ?_
  · have hcomm := commForm_mul_comm (S := trivialBrace (M2 p)) (fun a b => mem_annihilator_trivialBrace (hP a b))
      (hodd (card_M2 p))
    obtain ⟨t, ht, -⟩ := existsUnique_isType p hp ((card_twistElem (baerForm hP)).trans (card_M2 p))
    by_cases h3 : t = .cp3
    · -- An element of order `p³` would also generate `M₂`.
      subst h3
      obtain ⟨e⟩ := ht
      have : IsCyclic (Twist (baerForm hP)) := isCyclic_of_surjective e.symm e.symm.surjective
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Twist (baerForm hP))
      have hg' : orderOf g.val = orderOf g := orderOf_eq_orderOf_iff.mpr fun n => by
        rw [← twist_pow_val]; exact ⟨fun h => Twist.ext h, congrArg Twist.val⟩
      have := isCyclic_of_orderOf_eq_card g.val (hg'.trans (hg.trans (card_twistElem _)))
      exact (m2_not_comm p (isMulCommutative_iff.mp IsCyclic.isMulCommutative)).elim
    · have h := isType_inv hp ht h3
      rcases h.1.mp hcomm with rfl | rfl
      · exact ht.map MulEquiv.symm
      · simpa using hM.2.mp (hpow _ (h.2.mpr (.inl rfl)))
  · have hnc := altForm_not_comm (hodd (card_Cp2xCp p)) ω
    obtain ⟨t, ht, -⟩ := existsUnique_isType p hp ((card_twistElem (altForm ω)).trans (card_Cp2xCp p))
    have h3 : t ≠ .cp3 := by
      rintro rfl
      exact hnc (mul_comm_of_surjective ht.some.symm.surjective ht.some.symm.map_mul mul_comm)
    have h := isType_inv hp ht h3
    have h1 := mt h.1.mpr hnc
    have h2 : ¬ (t = .cpCubed ∨ t = .m1) := fun hm => by simpa using hA.2.mp (hpow _ (h.2.mpr hm))
    cases t
    exacts [(h3 rfl).elim, (h1 (.inl rfl)).elim, (h2 (.inl rfl)).elim, (h2 (.inr rfl)).elim, ht]

/-- Proposition `prop:fibre` for `(A, P) = (C_p³, M₁)`: `e'(P, A) = |Ω| e'(A, P)` and `|Ω| = |Aut A| / |Aut P| = p³ - 1`. -/
theorem ePrime_M1_CpCubed_eq_card_altForms (hp : 3 < p) :
    ePrime (M1 p) (CpCubed p) = Nat.card (altForms (CpCubed p)) * ePrime (CpCubed p) (M1 p) ∧
      (Nat.card (altForms (CpCubed p)) : ℚ) = Nat.card (MulAut (CpCubed p)) / Nat.card (MulAut (M1 p)) ∧
      Nat.card (altForms (CpCubed p)) = p ^ 3 - 1 := by
  have h := card_altForms_CpCubed_mul (p := p) (by omega)
  refine ⟨ePrime_eq_of_card hp (card_CpCubed p) (card_M1 p) (m1_not_comm p) h, ?_, ?_⟩
  · rw [eq_div_iff (by exact_mod_cast Nat.card_pos.ne')]; exact_mod_cast h
  · refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := MulAut (M1 p))) (h.trans ?_)
    rw [card_mulAut_CpCubed, card_mulAut_M1 p (by omega), show p ^ 3 - p = p * (p ^ 2 - 1) by
      rw [Nat.mul_sub]; ring_nf, show p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) by rw [Nat.mul_sub]; ring_nf]
    ring

/-- Proposition `prop:fibre` for `(A, P) = (C_{p²} × C_p, M₂)`: `e'(P, A) = |Ω| e'(A, P)` and
`|Ω| = |Aut A| / |Aut P| = p - 1`. -/
theorem ePrime_M2_Cp2xCp_eq_card_altForms (hp : 3 < p) :
    ePrime (M2 p) (Cp2xCp p) = Nat.card (altForms (Cp2xCp p)) * ePrime (Cp2xCp p) (M2 p) ∧
      (Nat.card (altForms (Cp2xCp p)) : ℚ) = Nat.card (MulAut (Cp2xCp p)) / Nat.card (MulAut (M2 p)) ∧
      Nat.card (altForms (Cp2xCp p)) = p - 1 := by
  have h := card_altForms_Cp2xCp_mul (p := p) (by omega)
  refine ⟨ePrime_eq_of_card hp (card_Cp2xCp p) (card_M2 p) (m2_not_comm p) h, ?_, ?_⟩
  · rw [eq_div_iff (by exact_mod_cast Nat.card_pos.ne')]; exact_mod_cast h
  · refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := MulAut (M2 p))) (h.trans ?_)
    rw [card_mulAut_Cp2xCp, card_mulAut_M2 p (by omega)]
    ring

end OrderP3
end SkewBraces
