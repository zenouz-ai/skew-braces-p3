import SkewBraces.FamilyHeis
import SkewBraces.Byott

set_option linter.style.header false

/-!
# Conjugation of the Heisenberg families by the stabiliser of `Z`

The stabiliser of the line `Z` acts on family I by the bilinear form of Step 15
and by the formulas (7.1) and (7.2). The same matrices give
node 10's formula (4.3) for family II.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- The matrix of `z ↦ e z + f₁ x + f₂ y`, `(x, y) ↦ X (x, y)`, in the basis `ρ, τ, σ`. -/
def stabMat (e : (ZMod p)ˣ) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p) :
    Matrix (Fin 3) (Fin 3) (ZMod p) :=
  !![e, f₂, f₁; 0, X.val 1 1, X.val 1 0; 0, X.val 0 1, X.val 0 0]

/-- Conjugacy of family I subgroups under the stabiliser of `Z`. -/
def FamOneConj (hp : 2 < p) (q q' : Cp2xCpParam p) : Prop :=
  ∃ (g : GL (Fin 3) (ZMod p)) (e : (ZMod p)ˣ) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p),
    g.val = stabMat p e X f₁ f₂ ∧
      famOne p hp q' = (famOne p hp q).map (autConjHom (autCpCubed p g))

/-- The matrix `D` of Step 15. -/
def formMat (q : Cp2xCpParam p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![q.val.1, q.val.2.2.1; q.val.2.2.2.1, q.val.2.2.2.2]

/-- Action of `stabMat` in point coordinates. -/
theorem stabMat_apply {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂)
    (z x y : ZMod p) :
    autCpCubed p g (pt p z x y) =
      pt p ((e : ZMod p) * z + f₁ * x + f₂ * y)
        (X.val 0 0 * x + X.val 0 1 * y) (X.val 1 0 * x + X.val 1 1 * y) := by
  rw [pt, autCpCubed_apply, pt, hg]
  apply congrArg (vecCpCubed p)
  funext i
  fin_cases i <;> simp [stabMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Every matrix `stabMat` is invertible, with determinant `e · det X`. -/
theorem exists_stabMat (e : (ZMod p)ˣ) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p) :
    ∃ g : GL (Fin 3) (ZMod p), g.val = stabMat p e X f₁ f₂ := by
  have hdet : (stabMat p e X f₁ f₂).det ≠ 0 := by
    have : (stabMat p e X f₁ f₂).det = (e : ZMod p) * X.val.det := by
      simp [stabMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring
    rw [this]
    exact mul_ne_zero (Units.ne_zero e) (Matrix.isUnits_det_units X).ne_zero
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl⟩

/-- A matrix that maps `Z` into itself has the form `stabMat`. -/
theorem eq_stabMat_of_map_rho (g : GL (Fin 3) (ZMod p)) (z : ZMod p)
    (h : autCpCubed p g (pt p 1 0 0) = pt p z 0 0) :
    ∃ e X f₁ f₂, g.val = stabMat p e X f₁ f₂ := by
  have hcol : g.val.mulVec ![1, 0, 0] = ![z, 0, 0] :=
    (vecCpCubed p).injective (by simpa [pt, autCpCubed_apply] using h)
  have h00 : g.val 0 0 = z := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 0
  have h10 : g.val 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 1
  have h20 : g.val 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 2
  have hdet : g.val.det = z * (g.val 1 1 * g.val 2 2 - g.val 1 2 * g.val 2 1) := by
    simp [Matrix.det_fin_three, h00, h10, h20]; ring
  have hz : z ≠ 0 := fun hz =>
    (Matrix.isUnits_det_units g).ne_zero (by rw [hdet, hz, zero_mul])
  have hblock : g.val 2 2 * g.val 1 1 - g.val 2 1 * g.val 1 2 ≠ 0 := by
    intro hb
    refine (Matrix.isUnits_det_units g).ne_zero ?_
    rw [hdet, show g.val 1 1 * g.val 2 2 - g.val 1 2 * g.val 2 1 = 0 by linear_combination hb,
      mul_zero]
  refine ⟨Units.mk0 z hz,
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![g.val 2 2, g.val 2 1; g.val 1 2, g.val 1 1]
      (by simpa [Matrix.det_fin_two] using hblock),
    g.val 0 2, g.val 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabMat, h00, h10, h20]

/-- A `stabMat` sends `ρ` to `e ρ`. -/
private theorem stabMat_map_rho {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂) :
    autCpCubed p g (pt p 1 0 0) = pt p (e : ZMod p) 0 0 := by
  simpa using stabMat_apply p hg 1 0 0

/-- The inverse of a `stabMat` still maps `Z` into itself. -/
private theorem inv_map_rho {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂) :
    autCpCubed p g⁻¹ (pt p 1 0 0) = pt p ((e⁻¹ : (ZMod p)ˣ) : ZMod p) 0 0 := by
  apply (autCpCubed p g).injective
  have hcancel : autCpCubed p g (autCpCubed p g⁻¹ (pt p 1 0 0)) = pt p 1 0 0 := by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rw [hcancel, stabMat_apply p hg]
  refine (pt_inj p).mpr ⟨?_, ?_, ?_⟩
  · rw [mul_zero, mul_zero, add_zero, add_zero, Units.mul_inv]
  · rw [mul_zero, mul_zero, add_zero]
  · rw [mul_zero, mul_zero, add_zero]

/-- A product of `stabMat` matrices still maps `Z` into itself. -/
private theorem mul_map_rho {g g' : GL (Fin 3) (ZMod p)} {e e' : (ZMod p)ˣ}
    {X X' : GL (Fin 2) (ZMod p)} {f₁ f₂ f₁' f₂' : ZMod p}
    (hg : g.val = stabMat p e X f₁ f₂) (hg' : g'.val = stabMat p e' X' f₁' f₂') :
    autCpCubed p (g' * g) (pt p 1 0 0) = pt p ((e' * e : (ZMod p)ˣ) : ZMod p) 0 0 := by
  rw [map_mul, MulAut.mul_apply, stabMat_map_rho p hg, stabMat_apply p hg']
  simp

/-- The identity matrix is a `stabMat`. -/
theorem one_eq_stabMat :
    (1 : GL (Fin 3) (ZMod p)).val = stabMat p 1 1 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabMat]

/-- Conjugacy of family I subgroups under the stabiliser of `Z` is an equivalence. -/
theorem equivalence_famOneConj (hp : 2 < p) : Equivalence (FamOneConj p hp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    refine ⟨1, 1, 1, 0, 0, one_eq_stabMat p, ?_⟩
    rw [map_one, autConjHom_one, Subgroup.map_id]
  · intro q q' ⟨g, e, X, f₁, f₂, hg, hmap⟩
    obtain ⟨e', X', f₁', f₂', hg'⟩ :=
      eq_stabMat_of_map_rho p g⁻¹ _ (inv_map_rho p hg)
    refine ⟨g⁻¹, e', X', f₁', f₂', hg', ?_⟩
    rw [hmap, Subgroup.map_map, ← autConjHom_mul, ← map_mul, inv_mul_cancel, map_one,
      autConjHom_one, Subgroup.map_id]
  · intro q q' q'' ⟨g, e, X, f₁, f₂, hg, h1⟩ ⟨g', e', X', f₁', f₂', hg', h2⟩
    obtain ⟨e'', X'', f₁'', f₂'', hg''⟩ :=
      eq_stabMat_of_map_rho p (g' * g) _ (mul_map_rho p hg hg')
    refine ⟨g' * g, e'', X'', f₁'', f₂'', hg'', ?_⟩
    rw [h2, h1, Subgroup.map_map, ← autConjHom_mul, ← map_mul]

/-- Comparing both sides of `α λ = λ' α` at a point. -/
private theorem conj_triAut_apply {g : GL (Fin 3) (ZMod p)}
    {A B C A' B' C' : ZMod p}
    (h : autCpCubed p g * triAut p A B C = triAut p A' B' C' * autCpCubed p g)
    (z x y : ZMod p) :
    autCpCubed p g (triAut p A B C (pt p z x y)) =
      triAut p A' B' C' (autCpCubed p g (pt p z x y)) :=
  congrArg (fun α : MulAut (CpCubed p) => α (pt p z x y)) h

/-- Step 17: conjugation by the stabiliser of `Z` keeps `B = 0`, and keeps `⟨τ⟩` if `B ≠ 0`. -/
theorem stabMat_conj_triAut {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂)
    {A B C A' B' C' : ZMod p}
    (h : autCpCubed p g * triAut p A B C = triAut p A' B' C' * autCpCubed p g) :
    (B = 0 ↔ B' = 0) ∧ (B ≠ 0 → X.val 0 1 = 0) := by
  have hσ := conj_triAut_apply p h 0 1 0
  have hτ := conj_triAut_apply p h 0 0 1
  simp only [triAut_apply, stabMat_apply p hg, mul_one, mul_zero, zero_add, add_zero,
    pt_inj] at hσ hτ
  have hx : X.val 0 1 * B = 0 := by
    apply add_left_cancel (a := X.val 0 0)
    rw [add_zero]
    exact hσ.2.1
  have hyσ : B' * X.val 0 0 = X.val 1 1 * B := (add_left_cancel hσ.2.2).symm
  have hyτ : B' * X.val 0 1 = 0 := by
    apply add_left_cancel (a := X.val 1 1)
    rw [add_zero]
    exact hτ.2.2.symm
  have hdet : X.val 0 0 * X.val 1 1 - X.val 0 1 * X.val 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using (Matrix.isUnits_det_units X).ne_zero
  refine ⟨⟨?_, ?_⟩, fun hB => ?_⟩
  · intro hB
    subst hB
    by_contra hB'
    have h00 : X.val 0 0 = 0 := (mul_eq_zero.mp (by simpa using hyσ)).resolve_left hB'
    have h01 : X.val 0 1 = 0 := (mul_eq_zero.mp hyτ).resolve_left hB'
    exact hdet (by simp [h00, h01])
  · intro hB'
    subst hB'
    by_contra hB
    have h11 : X.val 1 1 = 0 :=
      (mul_eq_zero.mp (by simpa [mul_comm] using hyσ.symm)).resolve_right hB
    have h01 : X.val 0 1 = 0 := (mul_eq_zero.mp hx).resolve_right hB
    exact hdet (by simp [h11, h01])
  · exact (mul_eq_zero.mp hx).resolve_right hB

/-- A conjugate of a regular subgroup of the same order is equal if it is contained. -/
private theorem map_eq_of_le {α : MulAut (CpCubed p)} {H K : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hK : IsRegular K) (hle : H.map (autConjHom α) ≤ K) :
    H.map (autConjHom α) = K :=
  Subgroup.eq_of_le_of_card_ge hle <| by
    rw [← Nat.card_congr (H.equivMapOfInjective (autConjHom α)
        (autConjHom_injective α)).toEquiv,
      card_eq_of_isRegular hK, card_eq_of_isRegular hH]

/-- When `b = 0`, the automorphism of family I is given by the form `D`. -/
private theorem lamOne_of_b_zero (q : Cp2xCpParam p) (hb : q.val.2.1 = 0) (x y : ZMod p) :
    lamOne p q x y =
      (q.val.1 * x + q.val.2.2.2.1 * y, 0,
        q.val.2.2.1 * x + q.val.2.2.2.2 * y) := by
  rcases q with ⟨⟨a, b, c, s, t⟩, _⟩
  change b = 0 at hb
  subst hb
  simp [lamOne]

/-- The four entries of `Xᵀ D' X = e D` give the bilinear identity. -/
private theorem form_identity_of_mat {e : (ZMod p)ˣ} {X : GL (Fin 2) (ZMod p)}
    (q q' : Cp2xCpParam p)
    (hD : X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q)
    (xu yu xv yv : ZMod p) :
    (e : ZMod p) *
        ((q.val.1 * xu + q.val.2.2.2.1 * yu) * xv +
          (q.val.2.2.1 * xu + q.val.2.2.2.2 * yu) * yv) =
      (q'.val.1 * (X.val 0 0 * xu + X.val 0 1 * yu) +
          q'.val.2.2.2.1 * (X.val 1 0 * xu + X.val 1 1 * yu)) *
        (X.val 0 0 * xv + X.val 0 1 * yv) +
      (q'.val.2.2.1 * (X.val 0 0 * xu + X.val 0 1 * yu) +
          q'.val.2.2.2.2 * (X.val 1 0 * xu + X.val 1 1 * yu)) *
        (X.val 1 0 * xv + X.val 1 1 * yv) := by
  have h00 := congrFun (congrFun hD 0) 0
  have h01 := congrFun (congrFun hD 0) 1
  have h10 := congrFun (congrFun hD 1) 0
  have h11 := congrFun (congrFun hD 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, formMat,
    Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h10 h11
  linear_combination -(xu * xv) * h00 - xu * yv * h01 - yu * xv * h10 - yu * yv * h11

/-- Conjugating a family I element with `b = 0`. -/
private theorem form_identity_of_map (hp : 2 < p) {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂)
    (q q' : Cp2xCpParam p) (hb : q.val.2.1 = 0) (hb' : q'.val.2.1 = 0)
    (hmap : famOne p hp q' = (famOne p hp q).map (autConjHom (autCpCubed p g)))
    (xu yu xv yv : ZMod p) :
    (e : ZMod p) *
        ((lamOne p q xu yu).1 * xv + (lamOne p q xu yu).2.2 * yv) =
      (lamOne p q' (X.val 0 0 * xu + X.val 0 1 * yu)
          (X.val 1 0 * xu + X.val 1 1 * yu)).1 *
        (X.val 0 0 * xv + X.val 0 1 * yv) +
      (lamOne p q' (X.val 0 0 * xu + X.val 0 1 * yu)
          (X.val 1 0 * xu + X.val 1 1 * yu)).2.2 *
        (X.val 1 0 * xv + X.val 1 1 * yv) := by
  let lam := triAut p (lamOne p q xu yu).1 (lamOne p q xu yu).2.1 (lamOne p q xu yu).2.2
  have hmem : (⟨pt p 0 xu yu, lam⟩ : Hol (CpCubed p)) ∈ famOne p hp q :=
    (mem_famOne p hp q 0 xu yu lam).mpr rfl
  have hmem' : autConjHom (autCpCubed p g) ⟨pt p 0 xu yu, lam⟩ ∈ famOne p hp q' := by
    rw [hmap]; exact Subgroup.mem_map_of_mem _ hmem
  rw [autConjHom_apply] at hmem'
  change (⟨autCpCubed p g (pt p 0 xu yu),
      autCpCubed p g * lam * (autCpCubed p g)⁻¹⟩ : Hol (CpCubed p)) ∈ famOne p hp q' at hmem'
  rw [stabMat_apply p hg] at hmem'
  have hlam' := (mem_famOne p hp q' _ _ _ _).mp hmem'
  have hconj := mul_inv_eq_iff_eq_mul.mp hlam'
  have happ := congrArg (fun α : MulAut (CpCubed p) => α (pt p 0 xv yv)) hconj
  simp only [MulAut.mul_apply, lam, triAut_apply, stabMat_apply p hg, lamOne_of_b_zero p q hb,
    lamOne_of_b_zero p q' hb', pt_inj] at happ
  simp only [lamOne_of_b_zero p q hb, lamOne_of_b_zero p q' hb']
  linear_combination happ.1

/-- (7.1), written as `Xᵀ D' X = e D`: conjugation of family I with `b = 0`. -/
theorem famOne_map_iff_formMat (hp : 2 < p) {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂)
    (q q' : Cp2xCpParam p) (hb : q.val.2.1 = 0) (hb' : q'.val.2.1 = 0) :
    famOne p hp q' = (famOne p hp q).map (autConjHom (autCpCubed p g)) ↔
      X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q := by
  constructor
  · intro hmap
    have hid := form_identity_of_map p hp hg q q' hb hb' hmap
    simp only [lamOne_of_b_zero p q hb, lamOne_of_b_zero p q' hb'] at hid
    -- Evaluate at the pairs of basis vectors σ, τ.
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [formMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination -hid 1 0 1 0
    · linear_combination -hid 1 0 0 1
    · linear_combination -hid 0 1 1 0
    · linear_combination -hid 0 1 0 1
  · intro hD
    refine (map_eq_of_le p (famOne_isRegular p hp q) (famOne_isRegular p hp q') ?_).symm
    rw [Subgroup.map_le_iff_le_comap]
    intro h hh
    obtain ⟨z, x, y, hz⟩ := exists_eq_pt p h.left
    rw [show h = ⟨pt p z x y, h.right⟩ from SemidirectProduct.ext hz rfl] at hh ⊢
    have hlam := (mem_famOne p hp q z x y h.right).mp hh
    change autConjHom (autCpCubed p g) ⟨pt p z x y, h.right⟩ ∈ famOne p hp q'
    rw [autConjHom_apply, stabMat_apply p hg, hlam, mem_famOne]
    refine (mul_inv_eq_iff_eq_mul).mpr (MulEquiv.ext fun u => ?_)
    obtain ⟨zv, xv, yv, rfl⟩ := exists_eq_pt p u
    have hid := form_identity_of_mat p q q' hD x y xv yv
    simp only [MulAut.mul_apply, triAut_apply, stabMat_apply p hg,
      lamOne_of_b_zero p q hb, lamOne_of_b_zero p q' hb', pt_inj]
    refine ⟨?_, ?_, ?_⟩
    · convert congrArg (fun t => (e : ZMod p) * zv + f₁ * xv + f₂ * yv + t) hid using 1 <;> ring
    · ring
    · ring

/-- Action of a lower-triangular stabiliser matrix in point coordinates. -/
private theorem lower_apply {g : GL (Fin 3) (ZMod p)} (e : ZMod p) (l n : (ZMod p)ˣ)
    (m f₁ f₂ : ZMod p)
    (hg : g.val = !![e, f₂, f₁; 0, (n : ZMod p), m; 0, 0, (l : ZMod p)])
    (z x y : ZMod p) :
    autCpCubed p g (pt p z x y) =
      pt p (e * z + f₁ * x + f₂ * y) ((l : ZMod p) * x) (m * x + (n : ZMod p) * y) := by
  rw [pt, autCpCubed_apply, pt, hg]
  apply congrArg (vecCpCubed p)
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- (7.2): conjugation of family I with `t = 0` by a lower triangular `X`. -/
theorem famOne_map_lower (hp : 2 < p) {g : GL (Fin 3) (ZMod p)} (e l n : (ZMod p)ˣ)
    (m f₁ f₂ : ZMod p) (hg : g.val =
      !![(e : ZMod p), f₂, f₁; 0, (n : ZMod p), m; 0, 0, (l : ZMod p)])
    (a b c s : ZMod p) :
    (famOne p hp ⟨(a, b, c, s, 0), mul_zero b⟩).map (autConjHom (autCpCubed p g)) =
      famOne p hp ⟨(e / l ^ 2 * (a - (c + s) * m / n + b * (c - s) / 2 * (1 / l - 1))
          + f₂ * b / l ^ 2,
        b * n / l ^ 2, e / (l * n) * c, e / (l * n) * s, 0), mul_zero _⟩ := by
  let q : Cp2xCpParam p := ⟨(a, b, c, s, 0), mul_zero b⟩
  let q' : Cp2xCpParam p :=
    ⟨(e / l ^ 2 * (a - (c + s) * m / n + b * (c - s) / 2 * (1 / l - 1)) + f₂ * b / l ^ 2,
      b * n / l ^ 2, e / (l * n) * c, e / (l * n) * s, 0), mul_zero _⟩
  refine map_eq_of_le p (famOne_isRegular p hp q) (famOne_isRegular p hp q') ?_
  rw [Subgroup.map_le_iff_le_comap]
  intro h hh
  obtain ⟨z, x, y, hz⟩ := exists_eq_pt p h.left
  rw [show h = ⟨pt p z x y, h.right⟩ from SemidirectProduct.ext hz rfl] at hh ⊢
  have hlam := (mem_famOne p hp q z x y h.right).mp hh
  change autConjHom (autCpCubed p g) ⟨pt p z x y, h.right⟩ ∈ famOne p hp q'
  rw [autConjHom_apply, lower_apply p (e : ZMod p) l n m f₁ f₂ hg, hlam, mem_famOne]
  refine (mul_inv_eq_iff_eq_mul).mpr (MulEquiv.ext fun u => ?_)
  obtain ⟨zv, xv, yv, rfl⟩ := exists_eq_pt p u
  have hl : (l : ZMod p) ≠ 0 := Units.ne_zero l
  have hn : (n : ZMod p) ≠ 0 := Units.ne_zero n
  have h2 := two_ne_zero_zmod p hp
  simp only [MulAut.mul_apply, triAut_apply, lower_apply p (e : ZMod p) l n m f₁ f₂ hg,
    lamOne, q, q', pt_inj]
  refine ⟨?_, trivial, ?_⟩
  · field_simp [hl, hn, h2]; ring
  · field_simp [hl, hn, h2]; ring

/-- Node 10, (4.3): conjugation of family II by a lower triangular `X`, with `e = det X`. -/
theorem famTwo_map_lower (hp : 2 < p) {g : GL (Fin 3) (ZMod p)} (l n : (ZMod p)ˣ)
    (m f₁ f₂ : ZMod p) (hg : g.val =
      !![(l * n : ZMod p), f₂, f₁; 0, (n : ZMod p), m; 0, 0, (l : ZMod p)])
    (k : (ZMod p)ˣ) (r q w : ZMod p) :
    (famTwo p hp k r q w).map (autConjHom (autCpCubed p g)) =
      famTwo p hp (l ^ 2 * k) (l * r + f₂ / n)
        (n * q + f₁ / l - m * (l * r + f₂ / n) / l - n * w / (2 * l) * (l - 1)) (n * w / l) := by
  refine map_eq_of_le p (famTwo_isRegular p hp k r q w)
    (famTwo_isRegular p hp (l ^ 2 * k) (l * r + f₂ / n)
      (n * q + f₁ / l - m * (l * r + f₂ / n) / l - n * w / (2 * l) * (l - 1)) (n * w / l)) ?_
  rw [Subgroup.map_le_iff_le_comap]
  intro h hh
  obtain ⟨z, x, y, hz⟩ := exists_eq_pt p h.left
  rw [show h = ⟨pt p z x y, h.right⟩ from SemidirectProduct.ext hz rfl] at hh ⊢
  have hlam := (mem_famTwo p hp k r q w z x y h.right).mp hh
  change autConjHom (autCpCubed p g) ⟨pt p z x y, h.right⟩ ∈
    famTwo p hp (l ^ 2 * k) (l * r + f₂ / n)
      (n * q + f₁ / l - m * (l * r + f₂ / n) / l - n * w / (2 * l) * (l - 1)) (n * w / l)
  rw [autConjHom_apply, lower_apply p ((l * n : (ZMod p)ˣ) : ZMod p) l n m f₁ f₂ hg, hlam,
    mem_famTwo]
  refine (mul_inv_eq_iff_eq_mul).mpr (MulEquiv.ext fun u => ?_)
  obtain ⟨zv, xv, yv, rfl⟩ := exists_eq_pt p u
  have hl : (l : ZMod p) ≠ 0 := Units.ne_zero l
  have hn : (n : ZMod p) ≠ 0 := Units.ne_zero n
  have hk : (k : ZMod p) ≠ 0 := Units.ne_zero k
  have h2 := two_ne_zero_zmod p hp
  simp only [MulAut.mul_apply, triAut_apply,
    lower_apply p ((l * n : (ZMod p)ˣ) : ZMod p) l n m f₁ f₂ hg, lamTwo, pt_inj,
    Units.val_mul, Units.val_pow_eq_pow_val]
  refine ⟨?_, trivial, ?_⟩
  · field_simp [hl, hn, hk, h2]; ring
  · field_simp [hl, hn, hk, h2]; ring

/-- If `X` is lower triangular, then `stabMat` has the form used in (7.2) and (4.3). -/
theorem lower_eq_of_X01 {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p}
    (hg : g.val = stabMat p e X f₁ f₂) (h01 : X.val 0 1 = 0) :
    ∃ l n : (ZMod p)ˣ, Matrix.GeneralLinearGroup.det X = l * n ∧
      g.val = !![(e : ZMod p), f₂, f₁; 0, (n : ZMod p), X.val 1 0; 0, 0, (l : ZMod p)] := by
  have hdet : X.val 0 0 * X.val 1 1 ≠ 0 := by
    simpa [Matrix.det_fin_two, h01] using (Matrix.isUnits_det_units X).ne_zero
  let l := Units.mk0 (X.val 0 0) (left_ne_zero_of_mul hdet)
  let n := Units.mk0 (X.val 1 1) (right_ne_zero_of_mul hdet)
  refine ⟨l, n, Units.ext (by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h01, l, n]), ?_⟩
  rw [hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stabMat, h01, l, n]

/-- If `stabMat e X f₁ f₂` maps a member of family II to another, then `X` is lower triangular. -/
theorem X01_of_famTwo_map (hp : 2 < p) {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂)
    {k k' : (ZMod p)ˣ} {r q w r' q' w' : ZMod p}
    (hmap : famTwo p hp k' r' q' w' =
      (famTwo p hp k r q w).map (autConjHom (autCpCubed p g))) : X.val 0 1 = 0 := by
  have hmem := Subgroup.mem_map_of_mem (autConjHom (autCpCubed p g))
    ((mem_famTwo p hp k r q w 1 0 0 _).mpr rfl)
  obtain ⟨z', x', y', hz'⟩ := exists_eq_pt p (autCpCubed p g (pt p 1 0 0))
  rw [← hmap, autConjHom_apply] at hmem
  dsimp only at hmem
  rw [hz'] at hmem
  have hlam := (mem_famTwo p hp k' r' q' w' z' x' y' _).mp hmem
  refine (stabMat_conj_triAut p hg (mul_inv_eq_iff_eq_mul.mp hlam)).2 ?_
  simp only [lamTwo, mul_zero, zero_mul, zero_div, sub_zero, one_div]
  exact inv_ne_zero (Units.ne_zero k)

end SkewBraces.OrderP3
