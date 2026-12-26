import SkewBraces.Groups
import SkewBraces.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Automorphisms of `C_p³` (thesis Lemma L2)

`Aut(C_p × C_p × C_p) ≅ GL₃(𝔽_p)`, so `|Aut(C_p³)| = (p³ - 1)(p³ - p)(p³ - p²)`.
The upper unitriangular matrices form a Sylow `p`-subgroup, so every regular subgroup of
`Hol(C_p³)` is `Aut`-conjugate to one whose automorphism parts are unitriangular.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

/-- Vectors in `𝔽_p³` as elements of `C_p³`. -/
def vecCpCubed : (Fin 3 → ZMod p) ≃ CpCubed p where
  toFun v := (Multiplicative.ofAdd (v 0), Multiplicative.ofAdd (v 1), Multiplicative.ofAdd (v 2))
  invFun x := ![x.1.toAdd, x.2.1.toAdd, x.2.2.toAdd]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem vecCpCubed_add (v w : Fin 3 → ZMod p) :
    vecCpCubed p (v + w) = vecCpCubed p v * vecCpCubed p w := rfl

private theorem vecCpCubed_symm_mul (x y : CpCubed p) :
    (vecCpCubed p).symm (x * y) = (vecCpCubed p).symm x + (vecCpCubed p).symm y := by
  ext i; fin_cases i <;> rfl

/-- Linear automorphisms of `𝔽_p³` are the group automorphisms of `C_p³`. -/
private def linToMulAut :
    ((Fin 3 → ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p)) ≃* MulAut (CpCubed p) where
  toFun f :=
    { toFun := fun x => vecCpCubed p (f ((vecCpCubed p).symm x))
      invFun := fun x => vecCpCubed p (f.symm ((vecCpCubed p).symm x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by rw [vecCpCubed_symm_mul, map_add, vecCpCubed_add] }
  invFun α :=
    { AddMonoidHom.toZModLinearMap p
        (AddMonoidHom.mk' (fun v => (vecCpCubed p).symm (α (vecCpCubed p v)))
          fun v w => by rw [vecCpCubed_add, map_mul, vecCpCubed_symm_mul]) with
      invFun := fun v => (vecCpCubed p).symm (α.symm (vecCpCubed p v))
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  left_inv f := LinearEquiv.ext fun v => by simp
  right_inv α := MulEquiv.ext fun x => by simp
  map_mul' f g := MulEquiv.ext fun x => by simp [MulAut.mul_apply]

/-- `Aut(C_p³) ≅ GL₃(𝔽_p)` (thesis Lemma L2). -/
def autCpCubed : GL (Fin 3) (ZMod p) ≃* MulAut (CpCubed p) :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).trans (linToMulAut p)

/-- The automorphism attached to a matrix acts on vectors by matrix multiplication. -/
theorem autCpCubed_apply (A : GL (Fin 3) (ZMod p)) (v : Fin 3 → ZMod p) :
    autCpCubed p A (vecCpCubed p v) = vecCpCubed p ((A : Matrix _ _ _).mulVec v) := by
  change vecCpCubed p (Matrix.mulVecLin (A : Matrix _ _ _)
    ((vecCpCubed p).symm (vecCpCubed p v))) = _
  rw [Equiv.symm_apply_apply, Matrix.mulVecLin_apply]

/-- `|Aut(C_p³)| = (p³ - 1)(p³ - p)(p³ - p²)`. -/
theorem card_mulAut_CpCubed :
    Nat.card (MulAut (CpCubed p)) = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
  rw [← Nat.card_congr (autCpCubed p).toEquiv, Matrix.card_GL_field, Fin.prod_univ_three]
  simp [ZMod.card]

/-- The upper unitriangular matrix with entries `a`, `b`, `c`. -/
def uniMat (a b c : ZMod p) : GL (Fin 3) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, a, b; 0, 1, c; 0, 0, 1]
    (by simp [Matrix.det_fin_three])

private theorem uniMat_mul (a b c a' b' c' : ZMod p) :
    uniMat p a b c * uniMat p a' b' c' = uniMat p (a + a') (b + a * c' + b') (c + c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uniMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem uniMat_zero : uniMat p 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uniMat]

private theorem uniMat_inv (a b c : ZMod p) :
    (uniMat p a b c)⁻¹ = uniMat p (-a) (a * c - b) (-c) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [uniMat_mul, ← uniMat_zero p]
  congr 1 <;> ring

private theorem uniMat_injective {a b c a' b' c' : ZMod p}
    (h : uniMat p a b c = uniMat p a' b' c') : (a, b, c) = (a', b', c') := by
  have := congrArg (fun A : GL (Fin 3) (ZMod p) =>
    let M : Matrix (Fin 3) (Fin 3) (ZMod p) := A
    (M 0 1, M 0 2, M 1 2)) h
  simpa [uniMat] using this

/-- The image in `Aut(C_p³)` of the upper unitriangular matrices. -/
def uniSub : Subgroup (MulAut (CpCubed p)) where
  carrier := {α | ∃ a b c : ZMod p, α = autCpCubed p (uniMat p a b c)}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨_, _, _, by rw [← map_mul, uniMat_mul]⟩
  one_mem' := ⟨0, 0, 0, by rw [uniMat_zero, map_one]⟩
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨_, _, _, by rw [← map_inv, uniMat_inv]⟩

private theorem card_uniSub : Nat.card (uniSub p) = p ^ 3 := by
  let f : ZMod p × ZMod p × ZMod p → uniSub p := fun q =>
    ⟨autCpCubed p (uniMat p q.1 q.2.1 q.2.2), q.1, q.2.1, q.2.2, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      exact uniMat_injective p ((autCpCubed p).injective (Subtype.ext_iff.mp h))
    · rintro ⟨_, a, b, c, rfl⟩
      exact ⟨(a, b, c), rfl⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

private theorem not_dvd_pow_sub_one {k : ℕ} (hk : 0 < k) : ¬ p ∣ p ^ k - 1 := by
  have hp : p.Prime := Fact.out
  intro h
  have h1 : p ∣ p ^ k - (p ^ k - 1) := Nat.dvd_sub (dvd_pow_self p hk.ne') h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- The unitriangular subgroup is a Sylow `p`-subgroup of `Aut(C_p³)`. -/
noncomputable def uniSylow : Sylow p (MulAut (CpCubed p)) :=
  Sylow.ofCard (uniSub p) <| by
    have hp : p.Prime := Fact.out
    have e1 : p ^ 3 - p = p * (p ^ 2 - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ']
    have e2 : p ^ 3 - p ^ 2 = p ^ 2 * (p ^ 1 - 1) := by
      rw [Nat.mul_sub, mul_one, pow_one, ← pow_succ]
    have hcard : Nat.card (MulAut (CpCubed p)) =
        p ^ 3 * ((p ^ 3 - 1) * (p ^ 2 - 1) * (p ^ 1 - 1)) := by
      rw [card_mulAut_CpCubed, e1, e2]
      generalize p ^ 3 - 1 = x
      generalize p ^ 2 - 1 = y
      generalize p ^ 1 - 1 = z
      ring
    have hm : ¬ p ∣ (p ^ 3 - 1) * (p ^ 2 - 1) * (p ^ 1 - 1) := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact not_dvd_pow_sub_one p (by norm_num) h
        · exact not_dvd_pow_sub_one p (by norm_num) h
      · exact not_dvd_pow_sub_one p (by norm_num) h
    have hm0 : (p ^ 3 - 1) * (p ^ 2 - 1) * (p ^ 1 - 1) ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
    rw [card_uniSub, hcard, Nat.factorization_mul (pow_ne_zero 3 hp.ne_zero) hm0,
      add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

/-- Every regular subgroup of `Hol(C_p³)` is `Aut`-conjugate to a regular subgroup whose
automorphism parts are upper unitriangular. -/
theorem exists_autConj_right_eq_uniMat {H : Subgroup (Hol (CpCubed p))} (hH : IsRegular H) :
    ∃ H' : Subgroup (Hol (CpCubed p)), IsRegular H' ∧ AutConj (CpCubed p) H H' ∧
      ∀ h ∈ H', ∃ a b c : ZMod p, h.right = autCpCubed p (uniMat p a b c) := by
  have hN : IsPGroup p (CpCubed p) := IsPGroup.iff_card.mpr ⟨3, card_CpCubed p⟩
  obtain ⟨α, hα⟩ := exists_autConj_le_holSubgroup hN (uniSylow p) hH
  exact ⟨H.map (autConjHom α), isRegular_map_autConjHom α hH, ⟨α, rfl⟩,
    fun h hh => mem_holSubgroup.mp (hα hh)⟩

end SkewBraces.OrderP3
