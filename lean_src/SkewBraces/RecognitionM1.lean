import SkewBraces.Recognition

set_option linter.style.header false
set_option linter.style.haveILetI false

/-!
# Recognition of `C_p³` and `M₁`

Presentations of the elementary abelian group and the Heisenberg group of order `p³`,
the exponent of `M₁` for odd `p`, and the order of `Aut(M₁)`.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A group of order `p³` is finite. -/
theorem finite_of_card_p3 {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) : Finite H :=
  Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)

private theorem nonempty_linearEquiv_of_card {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (hcard : Nat.card V = p ^ 3) : Nonempty (V ≃ₗ[ZMod p] ZMod p × ZMod p × ZMod p) := by
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hcard
  simpa using Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard

/-- An abelian group of order `p³` and exponent `p` is isomorphic to `C_p³`, because it is a vector space over
`ZMod p` of dimension `3`. -/
theorem nonempty_mulEquiv_CpCubed {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hcomm : ∀ a b : H, a * b = b * a) (hexp : ∀ a : H, a ^ p = 1) :
    Nonempty (H ≃* CpCubed p) := by
  let : CommGroup H := { ‹Group H› with mul_comm := hcomm }
  let : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule fun a => hexp a.toMul
  obtain ⟨e⟩ := nonempty_linearEquiv_of_card p (V := Additive H) hcard
  let ofV : ZMod p × ZMod p × ZMod p ≃ CpCubed p := ofAdd.prodCongr (ofAdd.prodCongr ofAdd)
  exact ⟨{ toEquiv := (Additive.ofMul.trans e.toEquiv).trans ofV
           map_mul' := fun a b => congrArg ofV (e.map_add (Additive.ofMul a) (Additive.ofMul b)) }⟩

/-- The centre of a non-abelian group of order `p³` has order `p`. -/
theorem card_center_eq_prime {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hnc : ¬ ∀ a b : H, a * b = b * a) : Nat.card (Subgroup.center H) = p := by
  have := finite_of_card_p3 p hcard
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow (G := H) hcard (by decide)
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · rw [hk, pow_one]
  -- Otherwise the quotient by the centre has order dividing `p`, so it is cyclic.
  have hdiv : Nat.card (H ⧸ Subgroup.center H) ∣ p := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
    refine Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos 2)
      ((mul_dvd_mul_right (pow_dvd_pow p hk2) _).trans (dvd_of_eq ?_))
    rw [← hk, mul_comm, ← h, hcard, pow_succ]
  have := isCyclic_of_card_dvd_prime hdiv
  exact (hnc (isMulCommutative_iff.mp (isMulCommutative_of_isCyclic_quotient_center_self H))).elim

/-- In a group of order `p³` every commutator is central. -/
theorem commutator_mem_center {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) (t y : H) :
    t * y * t⁻¹ * y⁻¹ ∈ Subgroup.center H := by
  by_cases hnc : ∀ a b : H, a * b = b * a
  · simp [hnc t y]
  have hquot : Nat.card (H ⧸ Subgroup.center H) = p ^ 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
    rw [hcard, card_center_eq_prime p hcard hnc, pow_succ] at h
    exact (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos h).symm
  have hcomm := isMulCommutative_iff.mp (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hquot)
  rw [← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hcomm (t : H ⧸ Subgroup.center H) y, mul_inv_cancel_right, mul_inv_cancel]

private abbrev m1Mk (a b c : ZMod p) : M1 p :=
  ⟨(ofAdd a, ofAdd b), ofAdd c⟩

private theorem m1Mk_mul (a b c a' b' c' : ZMod p) :
    m1Mk p a b c * m1Mk p a' b' c' = m1Mk p (a + a' + c * b') (b + b') (c + c') := by
  apply SemidirectProduct.ext
  · apply Prod.ext
    · change ofAdd a * ((actM1 p (ofAdd c)) (ofAdd a', ofAdd b')).1 =
        ofAdd (a + a' + c * b')
      simp [actM1, shearAut, add_assoc]
    · change ofAdd b * ((actM1 p (ofAdd c)) (ofAdd a', ofAdd b')).2 = ofAdd (b + b')
      simp [actM1, shearAut]
  · rfl

private theorem m1Mk_pow (a b c : ZMod p) (n : ℕ) :
    m1Mk p a b c ^ n = m1Mk p ((n : ZMod p) * a + (n.choose 2 : ZMod p) * c * b)
      ((n : ZMod p) * b) ((n : ZMod p) * c) := by
  induction n with
  | zero =>
    apply SemidirectProduct.ext
    · apply Prod.ext <;> simp [m1Mk]
    · simp [m1Mk]
  | succ n ih =>
    rw [pow_succ, ih, m1Mk_mul, Nat.choose_succ_succ, Nat.choose_one_right]
    congr 1
    · push_cast
      ring
    · push_cast
      ring
    · push_cast
      ring

private theorem m1Mk_eta (g : M1 p) :
    g = m1Mk p (toAdd g.left.1) (toAdd g.left.2) (toAdd g.right) := by
  apply SemidirectProduct.ext
  · apply Prod.ext <;> simp
  · simp

/-- For odd `p`, every element of `M₁` has order dividing `p`. -/
theorem m1_pow_prime (hp : 2 < p) (g : M1 p) : g ^ p = 1 := by
  rw [m1Mk_eta p g, m1Mk_pow]
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  have hz : ((p.choose 2 : ℕ) : ZMod p) = 0 := by
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  apply SemidirectProduct.ext
  · apply Prod.ext <;> simp [hz]
  · simp

/-- The elementary abelian group and the Heisenberg group are distinct. -/
theorem isEmpty_mulEquiv_CpCubed_M1 : IsEmpty (CpCubed p ≃* M1 p) := by
  refine ⟨fun e ↦ m1_not_comm p fun a b ↦ ?_⟩
  have hc := congrArg e (mul_comm (e.symm a) (e.symm b))
  simpa only [map_mul, MulEquiv.apply_symm_apply] using hc

private abbrev m1y : M1 p := m1Mk p 0 1 0
private abbrev m1t : M1 p := m1Mk p 0 0 1

private theorem m1_coords_commute (a b c a' b' c' : ZMod p) :
    Commute (m1Mk p a b c) (m1Mk p a' b' c') ↔ b * c' = b' * c := by
  constructor
  · intro h
    have := congrArg (fun g : M1 p ↦ toAdd g.left.1) h.eq
    simp only [m1Mk_mul, m1Mk, toAdd_ofAdd] at this
    have hcb : c * b' = c' * b := add_left_cancel (by
      convert this using 1; ring)
    rw [mul_comm b c', mul_comm b' c, hcb]
  · intro h
    change m1Mk p a b c * m1Mk p a' b' c' = m1Mk p a' b' c' * m1Mk p a b c
    rw [m1Mk_mul, m1Mk_mul]
    congr 1
    · have : c * b' = c' * b := by rw [mul_comm c b', mul_comm c' b, h]
      rw [this]
      ring
    · exact add_comm _ _
    · exact add_comm _ _

private theorem m1_not_commute : ¬ Commute (m1y p) (m1t p) := by
  rw [m1_coords_commute]; simp

/-- Two elements that do not commute generate a group of order `p³`, because groups of order `p²` are abelian. -/
private theorem closure_eq_top_of_not_commute {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    {y t : H} (hyt : ¬ Commute y t) : Subgroup.closure ({y, t} : Set H) = ⊤ := by
  have := finite_of_card_p3 p hcard
  let K := Subgroup.closure ({y, t} : Set H)
  have hKnc : ¬ IsMulCommutative K := fun h => hyt <| congrArg Subtype.val <| isMulCommutative_iff.mp h
    ⟨y, Subgroup.subset_closure (by simp)⟩ ⟨t, Subgroup.subset_closure (by simp)⟩
  obtain ⟨k, hk, hK⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (hcard ▸ K.card_subgroup_dvd_card)
  refine (Subgroup.card_eq_iff_eq_top K).mp ?_
  rcases (by omega : k ≤ 1 ∨ k = 2 ∨ k = 3) with h | rfl | rfl
  · have : IsCyclic K := isCyclic_of_card_dvd_prime (p := p) (by simpa [hK] using pow_dvd_pow p h)
    exact (hKnc IsCyclic.isMulCommutative).elim
  · exact (hKnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hK)).elim
  · exact hK.trans hcard.symm

/-- In a group of order `p³` and exponent `p`, the generators of `M₁` can be sent to any two elements that do not
commute. -/
private theorem exists_mulEquiv_M1 {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hexp : ∀ a : H, a ^ p = 1) {y t : H} (hyt : ¬ Commute y t) :
    ∃ e : M1 p ≃* H, e (m1y p) = y ∧ e (m1t p) = t := by
  have := finite_of_card_p3 p hcard
  let x := t * y * t⁻¹ * y⁻¹
  have hx (g : H) : Commute x g := (Subgroup.mem_center_iff.mp (commutator_mem_center p hcard t y) g).symm
  have hconj (k : ℕ) : t ^ k * y * (t ^ k)⁻¹ = x ^ k * y := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc t ^ (k + 1) * y * (t ^ (k + 1))⁻¹ = t * (t ^ k * y * (t ^ k)⁻¹) * t⁻¹ := by simp [pow_succ', mul_assoc]
        _ = x ^ k * (t * y * t⁻¹) := by rw [ih, ← mul_assoc, ← ((hx t).pow_left k).eq]; simp only [mul_assoc]
        _ = x ^ (k + 1) * y := by simp [x, pow_succ, mul_assoc]
  have hswap (k j : ℕ) : t ^ k * y ^ j = x ^ (k * j) * y ^ j * t ^ k := by
    rw [pow_mul, ← ((hx y).pow_left k).mul_pow, ← hconj, conj_pow, inv_mul_cancel_right]
  let X := cycLift x (hexp x)
  let Y := cycLift y (hexp y)
  let T := cycLift t (hexp t)
  have hTY (c b : ZMod p) : T (ofAdd c) * Y (ofAdd b) = X (ofAdd (c * b)) * Y (ofAdd b) * T (ofAdd c) := by
    refine (hswap c.val b.val).trans ?_
    congr 2
    exact pow_eq_pow_of_modEq (by rw [toAdd_ofAdd, ZMod.val_mul]; exact (Nat.mod_modEq _ _).symm) (hexp x)
  let f : M1 p →* H := MonoidHom.mk' (fun g => X g.left.1 * Y g.left.2 * T g.right) fun g h => by
    have hX (a : Cyc p) (g : H) : Commute (X a) g := (hx g).pow_left _
    obtain ⟨⟨a, b⟩, c⟩ := g
    obtain ⟨⟨a', b'⟩, c'⟩ := h
    let z := X (ofAdd (toAdd c * toAdd b'))
    change X (a * (a' * ofAdd (toAdd c * toAdd b'))) * Y (b * b') * T (c * c') = X a * Y b * T c * (X a' * Y b' * T c')
    calc _ = X a * X a' * (z * Y b) * Y b' * T c * T c' := by simp only [map_mul, z, mul_assoc]
      _ = X a * X a' * Y b * (z * Y b' * T c) * T c' := by rw [show z * Y b = Y b * z from hX _ _]; simp only [mul_assoc]
      _ = X a * (X a' * (Y b * T c)) * Y b' * T c' := by
        rw [show z * Y b' * T c = _ from (hTY (toAdd c) (toAdd b')).symm]; simp only [ofAdd_toAdd, mul_assoc]
      _ = _ := by rw [(hX a' (Y b * T c)).eq]; simp only [mul_assoc]
  have hy : f (m1y p) = y := by simp [f, Y, cycLift_gen]
  have ht : f (m1t p) = t := by simp [f, T, cycLift_gen]
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← closure_eq_top_of_not_commute p hcard hyt, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [⟨_, hy⟩, ⟨_, ht⟩]
  exact ⟨MulEquiv.ofBijective f
    ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, (card_M1 p).trans hcard.symm⟩), hy, ht⟩

/-- A nonabelian group of order `p³` and exponent `p` is isomorphic to `M₁`. -/
theorem nonempty_mulEquiv_M1_of_exponent {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hnc : ¬ ∀ a b : H, a * b = b * a) (hexp : ∀ a : H, a ^ p = 1) :
    Nonempty (H ≃* M1 p) := by
  push Not at hnc
  obtain ⟨y, t, hyt⟩ := hnc
  obtain ⟨e, -⟩ := exists_mulEquiv_M1 p hcard hexp hyt
  exact ⟨e.symm⟩

/-- An automorphism of `M₁` is determined by the images of `y` and `t`, which can be any two elements that do not
commute. -/
private theorem mulAut_M1_bijective (hp : 2 < p) : Function.Bijective
    (fun φ : MulAut (M1 p) => (⟨(φ (m1y p), φ (m1t p)), fun h => m1_not_commute p (φ.injective (by
      rw [map_mul, map_mul]; exact h))⟩ :
        {q : M1 p × M1 p // ¬ Commute q.1 q.2})) := by
  refine ⟨fun φ ψ h => ?_, fun ⟨⟨y, t⟩, h⟩ => ?_⟩
  · obtain ⟨hy, ht⟩ := Prod.mk.inj (congrArg Subtype.val h)
    refine MulEquiv.toMonoidHom_injective (MonoidHom.eq_of_eqOn_dense
      (closure_eq_top_of_not_commute p (card_M1 p) (m1_not_commute p)) ?_)
    rintro _ (rfl | rfl)
    exacts [hy, ht]
  · obtain ⟨e, hy, ht⟩ := exists_mulEquiv_M1 p (card_M1 p) (m1_pow_prime p hp) h
    exact ⟨e, Subtype.ext (Prod.ext hy ht)⟩

private def m1Mat (y' t' : M1 p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![toAdd y'.left.2, toAdd t'.left.2; toAdd y'.right, toAdd t'.right]

private theorem m1Mat_det (y' t' : M1 p) :
    (m1Mat p y' t').det =
      toAdd y'.left.2 * toAdd t'.right - toAdd t'.left.2 * toAdd y'.right := by
  simp [m1Mat, Matrix.det_fin_two_of]

private noncomputable def noncommEquivGL :
    { q : M1 p × M1 p // ¬ Commute q.1 q.2 } ≃
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × ZMod p × ZMod p where
  toFun q :=
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (m1Mat p q.val.1 q.val.2) <| by
      rw [m1Mat_det]
      exact sub_ne_zero.mpr fun h => q.property (by
        rw [m1Mk_eta p q.val.1, m1Mk_eta p q.val.2, m1_coords_commute]; exact h),
      toAdd q.val.1.left.1, toAdd q.val.2.left.1)
  invFun q :=
    ⟨(m1Mk p q.2.1 (q.1 0 0) (q.1 1 0), m1Mk p q.2.2 (q.1 0 1) (q.1 1 1)), by
      rw [m1_coords_commute]
      intro he
      apply (Matrix.GeneralLinearGroup.det q.1).ne_zero
      change (q.1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 0
      rw [Matrix.det_fin_two, sub_eq_zero]
      exact he⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact (m1Mk_eta p q.val.1).symm
    · exact (m1Mk_eta p q.val.2).symm
  right_inv q := by
    apply Prod.ext
    · apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [m1Mat]
    · simp

/-- `|Aut(M₁)| = p³(p − 1)(p² − 1)` for odd `p` (Thesis Lemma L5). -/
theorem card_mulAut_M1 (hp : 2 < p) :
    Nat.card (MulAut (M1 p)) = p ^ 3 * (p - 1) * (p ^ 2 - 1) := by
  rw [Nat.card_eq_of_bijective _ (mulAut_M1_bijective p hp), Nat.card_congr (noncommEquivGL p), Nat.card_prod,
    Nat.card_prod, Nat.card_zmod]
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) =
      (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp [ZMod.card]
  rw [hGL]
  have hp2 : p ^ 2 - p = p * (p - 1) := by
    rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rw [hp2]
  ring

end SkewBraces.OrderP3
