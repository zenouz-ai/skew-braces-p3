import SkewBraces.Transport
import SkewBraces.ConjHeis
import SkewBraces.RecognitionM1

set_option linter.style.header false

/-!
# Transport from the Heisenberg holomorph

Baer coordinates identify the regular subgroups of the Heisenberg holomorph
with those in the indicated affine subgroup, preserving automorphism conjugacy.
-/

namespace SkewBraces.OrderP3

open Matrix.GeneralLinearGroup (det)
open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- The subgroup `A`: all maps `z ↦ (det X) z + f₁ x + f₂ y`, `(x, y) ↦ X (x, y)`. -/
def autM1Lin : Subgroup (MulAut (CpCubed p)) := by
  let S : Submonoid (MulAut (CpCubed p)) :=
    { carrier := {α | ∃ (g : GL (Fin 3) (ZMod p)) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p),
        g.val = stabMat p (det X) X f₁ f₂ ∧ α = autCpCubed p g}
      mul_mem' := by
        rintro _ _ ⟨g, X, f₁, f₂, hg, rfl⟩ ⟨h, Y, t₁, t₂, hh, rfl⟩
        refine ⟨g * h, X * Y,
          (det X : ZMod p) * t₁ + f₁ * Y.val 0 0 + f₂ * Y.val 1 0,
          (det X : ZMod p) * t₂ + f₁ * Y.val 0 1 + f₂ * Y.val 1 1, ?_,
          (map_mul (autCpCubed p) g h).symm⟩
        change g.val * h.val = _
        rw [hg, hh, map_mul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [stabMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring
      one_mem' := ⟨1, 1, 0, 0, by simpa only [map_one] using one_eq_stabMat p,
        (map_one (autCpCubed p)).symm⟩ }
  refine { S with inv_mem' := ?_ }
  intro g hg
  exact (Submonoid.powers_le.mpr hg) (mem_powers_iff_mem_zpowers.mpr
    ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)))

/-- Membership in `A` is exactly the determinant condition on the matrix of the automorphism. -/
theorem mem_autM1Lin (g : GL (Fin 3) (ZMod p)) :
    autCpCubed p g ∈ autM1Lin p ↔ ∃ X f₁ f₂, g.val = stabMat p (det X) X f₁ f₂ := by
  constructor
  · rintro ⟨h, X, f₁, f₂, hh, heq⟩
    exact ⟨X, f₁, f₂, (autCpCubed p).injective heq ▸ hh⟩
  · rintro ⟨X, f₁, f₂, hg⟩
    exact ⟨g, X, f₁, f₂, hg, rfl⟩

/-- (T3): the unitriangular maps lie in `A`. -/
theorem triAut_mem_autM1Lin (a b c : ZMod p) : triAut p a b c ∈ autM1Lin p := by
  let X : GL (Fin 2) (ZMod p) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; b, 1] (by simp [Matrix.det_fin_two])
  have hX : det X = 1 := Units.ext (by
    simp [Matrix.GeneralLinearGroup.val_det_apply, X, Matrix.det_fin_two])
  refine (mem_autM1Lin p (uniMat p c a b)).mpr ⟨X, a, c, ?_⟩
  rw [hX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uniMat, stabMat, X]

private theorem card_autM1Lin : Nat.card (autM1Lin p) = p ^ 3 * (p - 1) * (p ^ 2 - 1) := by
  classical
  let g (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p) := (exists_stabMat p (det X) X f₁ f₂).choose
  have hg (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p) :
      (g X f₁ f₂).val = stabMat p (det X) X f₁ f₂ :=
    (exists_stabMat p (det X) X f₁ f₂).choose_spec
  let f (q : GL (Fin 2) (ZMod p) × ZMod p × ZMod p) : autM1Lin p :=
    ⟨autCpCubed p (g q.1 q.2.1 q.2.2), ⟨_, _, _, _, hg .., rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨X, f₁, f₂⟩ ⟨Y, t₁, t₂⟩ heq
      have h := congrArg Units.val ((autCpCubed p).injective (Subtype.ext_iff.mp heq))
      change (g X f₁ f₂).val = (g Y t₁ t₂).val at h
      rw [hg, hg] at h
      have hentry (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod p) => M i j) h
      refine Prod.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
        (Prod.ext (hentry 0 2) (hentry 0 1))
      fin_cases i <;> fin_cases j
      · exact hentry 2 2
      · exact hentry 2 1
      · exact hentry 1 2
      · exact hentry 1 1
    · rintro ⟨_, h, X, f₁, f₂, hh, rfl⟩
      refine ⟨(X, f₁, f₂), Subtype.ext (congrArg (autCpCubed p) (Units.ext ?_))⟩
      exact (hg X f₁ f₂).trans hh.symm
  have hGL : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp [ZMod.card]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_prod, Nat.card_zmod, hGL]
  rw [show p ^ 2 - p = p * (p - 1) by rw [sq, Nat.mul_sub_left_distrib, mul_one]]
  ring

private abbrev m1Coords (z x y : ZMod p) : M1 p := ⟨(ofAdd z, ofAdd x), ofAdd y⟩

private theorem m1Coords_mul (z x y z' x' y' : ZMod p) :
    m1Coords p z x y * m1Coords p z' x' y' =
      m1Coords p (z + (z' + y * x')) (x + x') (y + y') := rfl

private def baerCoords : M1 p ≃ CpCubed p where
  toFun u := pt p (toAdd u.left.1 - toAdd u.left.2 * toAdd u.right / 2)
    (toAdd u.left.2) (toAdd u.right)
  invFun w := m1Coords p (toAdd w.1 + toAdd w.2.2 * toAdd w.2.1 / 2)
    (toAdd w.2.2) (toAdd w.2.1)
  left_inv u := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · apply toAdd.injective
        exact sub_add_cancel ..
      · rfl
    · rfl
  right_inv w := by
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p w
    change pt p (z + x * y / 2 - x * y / 2) x y = pt p z x y
    rw [add_sub_cancel_right]

-- The central correction in the product in Baer coordinates.
private def correction (w v : CpCubed p) : CpCubed p :=
  pt p ((toAdd w.2.1 * toAdd v.2.2 - toAdd w.2.2 * toAdd v.2.1) / 2) 0 0

private theorem correction_pt (z x y z' x' y' : ZMod p) :
    correction p (pt p z x y) (pt p z' x' y') = pt p ((y * x' - x * y') / 2) 0 0 := rfl

private theorem baerCoords_mul (hp : 2 < p) (u v : M1 p) :
    baerCoords p (u * v) =
      baerCoords p u * baerCoords p v * correction p (baerCoords p u) (baerCoords p v) := by
  obtain ⟨⟨z, x⟩, y⟩ := u
  obtain ⟨⟨z', x'⟩, y'⟩ := v
  change baerCoords p (m1Coords p (toAdd z) (toAdd x) (toAdd y) *
    m1Coords p (toAdd z') (toAdd x') (toAdd y')) = _
  rw [m1Coords_mul]
  simp only [baerCoords, Equiv.coe_fn_mk, m1Coords, toAdd_ofAdd, correction_pt, pt_mul, pt_inj,
    add_zero, and_true]
  field_simp [two_ne_zero_zmod p hp]
  ring

private noncomputable def baerAction (u : M1 p) : MulAut (CpCubed p) :=
  triAut p (toAdd u.right / 2) 0 (-toAdd u.left.2 / 2)

private theorem baerAction_apply (u v : M1 p) :
    baerAction p u (baerCoords p v) =
      baerCoords p v * correction p (baerCoords p u) (baerCoords p v) := by
  simp only [baerAction, baerCoords, Equiv.coe_fn_mk, triAut_apply, correction_pt, pt_mul,
    pt_inj, zero_mul, add_zero, and_true]
  ring

private theorem stabMat_correction {g : GL (Fin 3) (ZMod p)} {X : GL (Fin 2) (ZMod p)}
    {f₁ f₂ : ZMod p} (hg : g.val = stabMat p (det X) X f₁ f₂) (w v : CpCubed p) :
    autCpCubed p g (correction p w v) =
      correction p (autCpCubed p g w) (autCpCubed p g v) := by
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p w
  obtain ⟨z', x', y', rfl⟩ := exists_eq_pt p v
  simp only [correction_pt, stabMat_apply p hg, mul_zero, add_zero, pt_inj, and_true]
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  ring

private def liftAut (hp : 2 < p) (β : autM1Lin p) : MulAut (M1 p) where
  toEquiv := ((baerCoords p).trans β.val.toEquiv).trans (baerCoords p).symm
  map_mul' u v := by
    change (baerCoords p).symm (β.val (baerCoords p (u * v))) =
      (baerCoords p).symm (β.val (baerCoords p u)) * (baerCoords p).symm (β.val (baerCoords p v))
    apply (baerCoords p).injective
    rw [Equiv.apply_symm_apply, baerCoords_mul p hp, baerCoords_mul p hp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, map_mul]
    obtain ⟨g, X, f₁, f₂, hg, hβ⟩ := β.property
    rw [hβ, stabMat_correction p hg]

private theorem baerCoords_liftAut (hp : 2 < p) (β : autM1Lin p) (u : M1 p) :
    baerCoords p (liftAut p hp β u) = β.val (baerCoords p u) :=
  (baerCoords p).apply_symm_apply _

private noncomputable def liftAutEquiv (hp : 2 < p) : autM1Lin p ≃* MulAut (M1 p) := by
  let f : autM1Lin p →* MulAut (M1 p) :=
    { toFun := liftAut p hp
      map_one' := MulEquiv.ext fun u => (baerCoords p).symm_apply_apply u
      map_mul' := by
        intro β γ
        apply MulEquiv.ext
        intro u
        apply (baerCoords p).injective
        simp only [MulAut.mul_apply, baerCoords_liftAut, Subgroup.coe_mul] }
  refine MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro β γ h
    apply Subtype.ext
    apply MulEquiv.ext
    intro w
    obtain ⟨u, rfl⟩ := (baerCoords p).surjective w
    have hu : liftAut p hp β u = liftAut p hp γ u := DFunLike.congr_fun h u
    rw [← baerCoords_liftAut p hp β, ← baerCoords_liftAut p hp γ, hu]
  · rw [card_autM1Lin, card_mulAut_M1 p hp]

/-- Step 3: the regular subgroups of `Hol M₁` are those of `C_p³ ⋊ A`, and `Aut M₁` becomes `A`. -/
theorem exists_regSub_M1_equiv (hp : 2 < p) (G : Type*) [Group G] [Finite G] :
    ∃ e : RegSub G (M1 p) ≃
        {H : RegSub G (CpCubed p) // H.val ≤ holSubgroup (autM1Lin p)},
      ∀ H K, AutConj (M1 p) H.val K.val ↔
        ∃ α ∈ autM1Lin p, (e K).val.val = (e H).val.val.map (autConjHom α) := by
  have hmul (u v : M1 p) :
      baerCoords p (u * v) = baerCoords p u * baerAction p u (baerCoords p v) := by
    rw [baerAction_apply, baerCoords_mul p hp, mul_assoc]
  exact exists_regSubTransport (baerCoords p) (baerAction p) (autM1Lin p) (liftAutEquiv p hp)
    hmul (baerCoords_liftAut p hp) (fun _ => triAut_mem_autM1Lin p ..) G

end SkewBraces.OrderP3
