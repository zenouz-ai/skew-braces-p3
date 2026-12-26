import SkewBraces.ConjHeis
import SkewBraces.CountsCpCubed
import SkewBraces.DualCount

set_option linter.style.header false

/-!
# Brace classes of type `C_p³`

For `c ≠ s`, conjugacy under the stabiliser of `Z` has `p + 1` orbits with `b = 0`
and `p` orbits with `b ≠ 0`. The abelian case has five orbits under the full automorphism group.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

private def detD (q : Cp2xCpParam p) : ZMod p :=
  q.val.1 * q.val.2.2.2.2 - q.val.2.2.1 * q.val.2.2.2.1

private def IsAlt (q : Cp2xCpParam p) : Prop :=
  q.val.1 = 0 ∧ q.val.2.2.2.2 = 0 ∧ q.val.2.2.1 + q.val.2.2.2.1 = 0

local instance (q : Cp2xCpParam p) : Decidable (IsAlt p q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def formEval (q : Cp2xCpParam p) (xu yu xv yv : ZMod p) : ZMod p :=
  (q.val.1 * xu + q.val.2.2.2.1 * yu) * xv + (q.val.2.2.1 * xu + q.val.2.2.2.2 * yu) * yv

private def colsMat (xv yv xw yw : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![xv, xw; yv, yw]

private abbrev NeIndex := Option (ZMod p) ⊕ {s : ZMod p // s ≠ 1} ⊕ Unit

private lemma half_ne_neg_half (hp : 2 < p) : (1 / 2 : ZMod p) ≠ -(1 / 2) := by
  intro h
  have h2 := two_ne_zero_zmod p hp
  field_simp [h2] at h
  exact h2 (by linear_combination h)

private lemma ratio_ne_one {c s : ZMod p} (hc : c ≠ 0) (hcs : c ≠ s) : s / c ≠ 1 := by
  intro h
  exact hcs (((div_eq_iff hc).mp h).trans (one_mul c)).symm

private def neInvariant (q : Cp2xCpParam p) (hcs : q.val.2.2.1 ≠ q.val.2.2.2.1) : NeIndex p :=
  if q.val.2.1 = 0 then
    if IsAlt p q then .inl none
    else .inl (some (detD p q / paramDelta p q ^ 2))
  else if hc : q.val.2.2.1 = 0 then .inr (.inr ())
  else .inr (.inl ⟨q.val.2.2.2.1 / q.val.2.2.1, ratio_ne_one p hc hcs⟩)

private def neNormalForm (hp : 2 < p) :
    NeIndex p → {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1}
  | .inl none => ⟨⟨(0, 0, 1 / 2, -(1 / 2), 0), by simp⟩, half_ne_neg_half p hp⟩
  | .inl (some Δ) => ⟨⟨(1, 0, 1, 0, Δ), by simp⟩, by simp⟩
  | .inr (.inl s) => ⟨⟨(0, 1, 1, s.val, 0), by simp⟩, Ne.symm s.property⟩
  | .inr (.inr _) => ⟨⟨(0, 1, 0, 1, 0), by simp⟩, by simp⟩

private def orbitEquiv {Q I : Type} {R : Q → Q → Prop} (inv : Q → I) (nf : I → Q)
    (hinv : ∀ q q', R q q' → inv q = inv q') (hreach : ∀ q, R q (nf (inv q)))
    (hnf : ∀ i, inv (nf i) = i) : Quot R ≃ I where
  toFun := Quot.lift inv hinv
  invFun := Quot.mk R ∘ nf
  left_inv := Quot.ind fun q => (Quot.sound (hreach q)).symm
  right_inv := hnf

/-- Conjugation by the stabiliser of `Z` keeps `b = 0`, and keeps `⟨τ⟩` if `b ≠ 0`. -/
theorem stabMat_b_of_map (hp : 2 < p) {q q' : Cp2xCpParam p}
    {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ} {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p}
    (hg : g.val = stabMat p e X f₁ f₂)
    (hmap : famOne p hp q' = (famOne p hp q).map (autConjHom (autCpCubed p g))) :
    (q'.val.2.1 = 0 → q.val.2.1 = 0) ∧ (q.val.2.1 ≠ 0 → X.val 0 1 = 0) := by
  have hmem : autConjHom (autCpCubed p g) ⟨pt p 0 1 0,
      triAut p (lamOne p q 1 0).1 (lamOne p q 1 0).2.1 (lamOne p q 1 0).2.2⟩ ∈ famOne p hp q' := by
    rw [hmap]
    exact Subgroup.mem_map_of_mem _ ((mem_famOne p hp q 0 1 0 _).mpr rfl)
  obtain ⟨z', x', y', hz'⟩ := exists_eq_pt p (autCpCubed p g (pt p 0 1 0))
  rw [autConjHom_apply] at hmem
  dsimp only at hmem
  rw [hz'] at hmem
  have hlam := (mem_famOne p hp q' z' x' y' _).mp hmem
  have hst := stabMat_conj_triAut p hg (mul_inv_eq_iff_eq_mul.mp hlam)
  simp only [lamOne, mul_one] at hst
  exact ⟨fun hb' => hst.1.mpr (by simp [hb']), hst.2⟩

/-- Whether `b = 0` does not change under the stabiliser of `Z`. -/
theorem b_eq_zero_iff_conj (hp : 2 < p) {q q' : Cp2xCpParam p}
    (h : FamOneConj p hp q q') : q.val.2.1 = 0 ↔ q'.val.2.1 = 0 := by
  have imp {u v : Cp2xCpParam p} (huv : FamOneConj p hp u v) : v.val.2.1 = 0 → u.val.2.1 = 0 := by
    obtain ⟨_, _, _, _, _, hg, hmap⟩ := huv
    exact (stabMat_b_of_map p hp hg hmap).1
  exact ⟨imp ((equivalence_famOneConj p hp).symm h), imp h⟩

/-- By (7.1), `c - s` is multiplied by `e / det X`. -/
theorem form_delta_of_mat {e : (ZMod p)ˣ} {X : GL (Fin 2) (ZMod p)}
    {q q' : Cp2xCpParam p}
    (hD : X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q) :
    X.val.det * paramDelta p q' = (e : ZMod p) * paramDelta p q := by
  have h01 := congrFun (congrFun hD 0) 1
  have h10 := congrFun (congrFun hD 1) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, formMat,
    Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01 h10
  simp only [paramDelta, Matrix.det_fin_two]
  linear_combination h01 - h10

private lemma form_det_of_mat {e : (ZMod p)ˣ} {X : GL (Fin 2) (ZMod p)}
    {q q' : Cp2xCpParam p}
    (hD : X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q) :
    X.val.det ^ 2 * detD p q' = (e : ZMod p) ^ 2 * detD p q := by
  have hdet := congrArg Matrix.det hD
  have hf (u : Cp2xCpParam p) : (formMat p u).det = detD p u := by
    simp [formMat, detD, Matrix.det_fin_two]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, hf, hf,
    Fintype.card_fin] at hdet
  linear_combination hdet

private lemma isAlt_iff_add_transpose (hp : 2 < p) (q : Cp2xCpParam p) :
    IsAlt p q ↔ formMat p q + (formMat p q).transpose = 0 := by
  have h2 := two_ne_zero_zmod p hp
  constructor
  · rintro ⟨ha, ht, hs⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [formMat, ha, ht, hs, add_comm]
  · intro h
    have h00 : q.val.1 + q.val.1 = 0 := by simpa [formMat] using congrFun (congrFun h 0) 0
    have h11 : q.val.2.2.2.2 + q.val.2.2.2.2 = 0 := by
      simpa [formMat] using congrFun (congrFun h 1) 1
    have h01 : q.val.2.2.1 + q.val.2.2.2.1 = 0 := by
      simpa [formMat] using congrFun (congrFun h 0) 1
    refine ⟨?_, ?_, h01⟩
    · have h2a : (2 : ZMod p) * q.val.1 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp h2a).resolve_left h2
    · have h2t : (2 : ZMod p) * q.val.2.2.2.2 = 0 := by linear_combination h11
      exact (mul_eq_zero.mp h2t).resolve_left h2

private lemma form_alt_iff_of_mat (hp : 2 < p) {e : (ZMod p)ˣ} {X : GL (Fin 2) (ZMod p)}
    {q q' : Cp2xCpParam p}
    (hD : X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q) :
    IsAlt p q ↔ IsAlt p q' := by
  rw [isAlt_iff_add_transpose p hp, isAlt_iff_add_transpose p hp]
  have hT : X.val.transpose * (formMat p q').transpose * X.val =
      (e : ZMod p) • (formMat p q).transpose := by
    simpa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.mul_assoc] using
      congrArg Matrix.transpose hD
  have hadd : X.val.transpose * (formMat p q' + (formMat p q').transpose) * X.val =
      (e : ZMod p) • (formMat p q + (formMat p q).transpose) := by
    rw [Matrix.mul_add, Matrix.add_mul, hD, hT, smul_add]
  have hXt : IsUnit X.val.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_transpose]; exact Matrix.isUnits_det_units X)
  rw [← smul_eq_zero_iff_right (Units.ne_zero e), ← hadd,
    X.isUnit.mul_left_eq_zero, hXt.mul_right_eq_zero]

private lemma formMat_mul_cols (q : Cp2xCpParam p) (xv yv xw yw : ZMod p) :
    (colsMat p xv yv xw yw).transpose * formMat p q * colsMat p xv yv xw yw =
      !![formEval p q xv yv xv yv, formEval p q xv yv xw yw;
        formEval p q xw yw xv yv, formEval p q xw yw xw yw] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colsMat, formMat, formEval, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma formMat_conj_of_cols (e : (ZMod p)ˣ) {xv yv xw yw : ZMod p}
    (hdet : xv * yw - xw * yv ≠ 0) (q q' : Cp2xCpParam p)
    (hq' : formMat p q' = (e : ZMod p) •
      ((colsMat p xv yv xw yw).transpose * formMat p q * colsMat p xv yv xw yw)) :
    ∃ X : GL (Fin 2) (ZMod p),
      X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q := by
  let M := Matrix.GeneralLinearGroup.mkOfDetNeZero (colsMat p xv yv xw yw)
    (by simpa [colsMat, Matrix.det_fin_two] using hdet)
  refine ⟨M⁻¹, ?_⟩
  rw [hq', Matrix.mul_smul, Matrix.smul_mul]
  change (e : ZMod p) •
    ((M⁻¹).val.transpose * (M.val.transpose * formMat p q * M.val) * (M⁻¹).val) = _
  simp only [Matrix.mul_assoc, M.mul_inv, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, M.mul_inv, Matrix.transpose_one,
    Matrix.one_mul]

private lemma exists_form_diag_ne_zero (q : Cp2xCpParam p) (hnalt : ¬ IsAlt p q) :
    ∃ x y, formEval p q x y x y ≠ 0 := by
  by_cases ha : q.val.1 = 0
  · by_cases ht : q.val.2.2.2.2 = 0
    · refine ⟨1, 1, ?_⟩
      have hsum : q.val.2.2.1 + q.val.2.2.2.1 ≠ 0 := fun hs => hnalt ⟨ha, ht, hs⟩
      simpa [formEval, ha, ht, add_comm] using hsum
    · exact ⟨0, 1, by simpa [formEval] using ht⟩
  · exact ⟨1, 0, by simpa [formEval] using ha⟩

private lemma famOneConj_form (hp : 2 < p) (e : (ZMod p)ˣ) (X : GL (Fin 2) (ZMod p))
    {q q' : Cp2xCpParam p} (hb : q.val.2.1 = 0) (hb' : q'.val.2.1 = 0)
    (hD : X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q) :
    FamOneConj p hp q q' := by
  obtain ⟨g, hg⟩ := exists_stabMat p e X 0 0
  exact ⟨g, e, X, 0, 0, hg, (famOne_map_iff_formMat p hp hg q q' hb hb').mpr hD⟩

private def lowerParam (e l n : (ZMod p)ˣ) (m f₂ a b c s : ZMod p) : Cp2xCpParam p :=
  ⟨(↑e / ↑l ^ 2 * (a - (c + s) * m / ↑n + b * (c - s) / 2 * (1 / ↑l - 1)) + f₂ * b / ↑l ^ 2,
    b * ↑n / ↑l ^ 2, ↑e / (↑l * ↑n) * c, ↑e / (↑l * ↑n) * s, 0), mul_zero _⟩

private lemma famOneConj_lower (hp : 2 < p) (e l n : (ZMod p)ˣ) (m f₁ f₂ a b c s : ZMod p) :
    FamOneConj p hp ⟨(a, b, c, s, 0), mul_zero b⟩ (lowerParam p e l n m f₂ a b c s) := by
  let Xmat : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(l : ZMod p), 0; m, (n : ZMod p)]
  let X := Matrix.GeneralLinearGroup.mkOfDetNeZero Xmat
    (by simp [Xmat, Matrix.det_fin_two, Units.ne_zero])
  obtain ⟨g, hg⟩ := exists_stabMat p e X f₁ f₂
  have hgL : g.val = !![(e : ZMod p), f₂, f₁; 0, (n : ZMod p), m; 0, 0, (l : ZMod p)] := by
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stabMat, X, Xmat]
  exact ⟨g, e, X, f₁, f₂, hg, (famOne_map_lower p hp e l n m f₁ f₂ hgL a b c s).symm⟩

/-- For `b ≠ 0`, conjugacy by the stabiliser of `Z` acts by the lower-triangular formula (7.2). -/
private lemma lower_of_conj (hp : 2 < p) {q q' : Cp2xCpParam p}
    (h : FamOneConj p hp q q') (hb : q.val.2.1 ≠ 0) :
    ∃ (e l n : (ZMod p)ˣ) (m f₂ : ZMod p),
      q' = lowerParam p e l n m f₂ q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2.1 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b ≠ 0 at hb
  have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
  subst ht
  obtain ⟨g, e, X, f₁, f₂, hg, hmap⟩ := h
  obtain ⟨l, n, -, hgL⟩ := lower_eq_of_X01 p hg ((stabMat_b_of_map p hp hg hmap).2 hb)
  exact ⟨e, l, n, X.val 1 0, f₂, famOne_injective p hp
    (hmap.trans (famOne_map_lower p hp e l n (X.val 1 0) f₁ f₂ hgL a b c s))⟩

private lemma ratio_of_form {e : (ZMod p)ˣ} {X : GL (Fin 2) (ZMod p)} {q q' : Cp2xCpParam p}
    (hD : X.val.transpose * formMat p q' * X.val = (e : ZMod p) • formMat p q)
    (hδ : paramDelta p q ≠ 0) :
    detD p q' / paramDelta p q' ^ 2 = detD p q / paramDelta p q ^ 2 := by
  have hdet : X.val.det ≠ 0 := (Matrix.isUnits_det_units X).ne_zero
  have hδeq : paramDelta p q' = (e : ZMod p) * paramDelta p q / X.val.det := by
    rw [eq_div_iff hdet, mul_comm]; exact form_delta_of_mat p hD
  have hΔeq : detD p q' = (e : ZMod p) ^ 2 * detD p q / X.val.det ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hdet), mul_comm]; exact form_det_of_mat p hD
  rw [hδeq, hΔeq]
  field_simp [hdet, Units.ne_zero e, hδ]

private lemma neInvariant_conj (hp : 2 < p) {q q' : Cp2xCpParam p}
    (hcs : q.val.2.2.1 ≠ q.val.2.2.2.1) (hcs' : q'.val.2.2.1 ≠ q'.val.2.2.2.1)
    (h : FamOneConj p hp q q') :
    neInvariant p q hcs = neInvariant p q' hcs' := by
  by_cases hb : q.val.2.1 = 0
  · have hb' := (b_eq_zero_iff_conj p hp h).mp hb
    obtain ⟨g, e, X, f₁, f₂, hg, hmap⟩ := h
    have hD := (famOne_map_iff_formMat p hp hg q q' hb hb').mp hmap
    have halt := form_alt_iff_of_mat p hp hD
    simp only [neInvariant, hb, hb', halt]
    split_ifs <;> simp [ratio_of_form p hD (sub_ne_zero.mpr hcs)]
  · obtain ⟨e, l, n, m, f₂, rfl⟩ := lower_of_conj p hp h hb
    have hk : (e : ZMod p) / (l * n) ≠ 0 :=
      div_ne_zero (Units.ne_zero e) (mul_ne_zero (Units.ne_zero l) (Units.ne_zero n))
    have hb' : (lowerParam p e l n m f₂ q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2.1).val.2.1 ≠ 0 :=
      div_ne_zero (mul_ne_zero hb (Units.ne_zero n)) (pow_ne_zero 2 (Units.ne_zero l))
    simp only [neInvariant, hb, hb']
    dsimp only [lowerParam]
    by_cases hc : q.val.2.2.1 = 0
    · simp [hc]
    · simp [hc, mul_ne_zero hk hc, mul_div_mul_left _ _ hk]

private lemma reach_alt (hp : 2 < p) {q : Cp2xCpParam p}
    (hb : q.val.2.1 = 0) (hcs : q.val.2.2.1 ≠ q.val.2.2.2.1) (halt : IsAlt p q) :
    FamOneConj p hp q (neNormalForm p hp (neInvariant p q hcs)).val := by
  have ⟨ha, ht, hsum⟩ := halt
  have hs : q.val.2.2.2.1 = -q.val.2.2.1 := by linear_combination hsum
  have hc : q.val.2.2.1 ≠ 0 := fun hc => hcs (by rw [hc, hs, hc, neg_zero])
  have h2 := two_ne_zero_zmod p hp
  let e := Units.mk0 (2 * q.val.2.2.1)⁻¹ (inv_ne_zero (mul_ne_zero h2 hc))
  refine famOneConj_form p hp e 1 hb (by simp [neNormalForm, neInvariant, hb, halt]) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formMat, neNormalForm, neInvariant, hb, halt, ha, ht, hs, e] <;> field_simp [h2, hc]

private lemma reach_nonalt (hp : 2 < p) {q : Cp2xCpParam p}
    (hb : q.val.2.1 = 0) (hcs : q.val.2.2.1 ≠ q.val.2.2.2.1) (hnalt : ¬ IsAlt p q) :
    FamOneConj p hp q (neNormalForm p hp (neInvariant p q hcs)).val := by
  obtain ⟨xv, yv, hε⟩ := exists_form_diag_ne_zero p q hnalt
  let ε := formEval p q xv yv xv yv
  let δ := paramDelta p q
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hcs
  -- Choose w in the left kernel of D(·, v), scaled so that D(v, w) = ε.
  let xw := -(q.val.2.2.2.1 * xv + q.val.2.2.2.2 * yv) / δ
  let yw := (q.val.1 * xv + q.val.2.2.1 * yv) / δ
  have hdet : xv * yw - xw * yv ≠ 0 := by
    have : xv * yw - xw * yv = ε / δ := by simp [ε, xw, yw, formEval]; field_simp [hδ]; ring
    rw [this]
    exact div_ne_zero hε hδ
  have hvw : formEval p q xv yv xw yw = ε := by
    simp [formEval, xw, yw, δ, paramDelta, ε]; field_simp [hδ]; ring
  have hwv : formEval p q xw yw xv yv = 0 := by
    simp [formEval, xw, yw]; field_simp [hδ]; ring
  let e := Units.mk0 ε⁻¹ (inv_ne_zero hε)
  let t' := (e : ZMod p) * formEval p q xw yw xw yw
  let q' : Cp2xCpParam p := ⟨(1, 0, 1, 0, t'), by simp⟩
  have hcols : formMat p q' = (e : ZMod p) •
      ((colsMat p xv yv xw yw).transpose * formMat p q * colsMat p xv yv xw yw) := by
    rw [formMat_mul_cols]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [formMat, q', e, hvw, hwv, t', ε, inv_mul_cancel₀ hε]
  obtain ⟨X, hD⟩ := formMat_conj_of_cols p e hdet q q' hcols
  have hconj := famOneConj_form p hp e X hb (by simp [q']) hD
  have ht' : t' = detD p q / paramDelta p q ^ 2 := by
    simpa [detD, paramDelta, q'] using ratio_of_form p hD hδ
  have hnf : (neNormalForm p hp (neInvariant p q hcs)).val = q' := by
    apply Subtype.ext
    simp [neNormalForm, neInvariant, hb, hnalt, ht', q']
  rwa [hnf]

private lemma reach_b_ne (hp : 2 < p) {q : Cp2xCpParam p}
    (hb : q.val.2.1 ≠ 0) (hcs : q.val.2.2.1 ≠ q.val.2.2.2.1) :
    FamOneConj p hp q (neNormalForm p hp (neInvariant p q hcs)).val := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b ≠ 0 at hb
  change c ≠ s at hcs
  have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
  subst ht
  let bU := Units.mk0 b hb
  -- Apply (7.2) once with l = 1, m = 0, n = b⁻¹, f₂ = -e a / b to reach the normal form.
  by_cases hc : c = 0
  · have hs : s ≠ 0 := fun hs => hcs (hc.trans hs.symm)
    let e := Units.mk0 (b * s)⁻¹ (inv_ne_zero (mul_ne_zero hb hs))
    convert famOneConj_lower p hp e 1 bU⁻¹ 0 0 (-(e : ZMod p) * a / b) a b c s using 1
    apply Subtype.ext
    dsimp only [lowerParam]
    simp [neNormalForm, neInvariant, hb, hc, bU, e]
    field_simp [hb, hs]
  · let e := Units.mk0 (b * c)⁻¹ (inv_ne_zero (mul_ne_zero hb hc))
    convert famOneConj_lower p hp e 1 bU⁻¹ 0 0 (-(e : ZMod p) * a / b) a b c s using 1
    apply Subtype.ext
    dsimp only [lowerParam]
    simp [neNormalForm, neInvariant, hb, hc, bU, e]
    field_simp [hb, hc]

private lemma neInvariant_nf (hp : 2 < p) (i : NeIndex p) :
    neInvariant p (neNormalForm p hp i).val (neNormalForm p hp i).property = i := by
  rcases i with (_ | Δ) | s | u <;>
    simp [neInvariant, neNormalForm, IsAlt, detD, paramDelta]

private lemma card_neIndex : Nat.card (NeIndex p) = 2 * p + 1 := by
  have hsub : Fintype.card {s : ZMod p // s ≠ 1} = p - 1 := by
    rw [Fintype.card_subtype_compl (fun s : ZMod p => s = 1), Fintype.card_subtype_eq, ZMod.card]
  rw [Nat.card_eq_fintype_card]
  simp [NeIndex, Fintype.card_sum, Fintype.card_option, ZMod.card, hsub]
  have : 1 ≤ p := (Fact.out : p.Prime).one_le
  omega

/-- Non-abelian family I parameters form `2p+1` orbits under the stabiliser of `Z`. -/
theorem card_famOneOrbits_of_ne (hp : 2 < p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} =>
      FamOneConj p hp q.val q'.val) = 2 * p + 1 := by
  refine (Nat.card_congr (orbitEquiv
    (fun q : {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} => neInvariant p q.val q.property)
    (neNormalForm p hp) ?_ ?_ ?_)).trans (card_neIndex p)
  · intro q q' h
    exact neInvariant_conj p hp q.property q'.property h
  · intro q
    by_cases hb : q.val.val.2.1 = 0
    · by_cases halt : IsAlt p q.val
      · exact reach_alt p hp hb q.property halt
      · exact reach_nonalt p hp hb q.property halt
    · exact reach_b_ne p hp hb q.property
  · exact neInvariant_nf p hp

private theorem isEmpty_regSub_CpCubed (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    IsEmpty (RegSub G (CpCubed p)) := by
  refine ⟨fun H => ?_⟩
  obtain ⟨e⟩ := H.property.2
  exact (mulEquiv_CpCubed_or_M1_of_isRegular p hp H.property.1).elim
    (hC ∘ Nonempty.map e.symm.trans) (hM ∘ Nonempty.map e.symm.trans)

/-- The Hopf–Galois count for type `C_p³` vanishes outside the two groups in Step 9. -/
theorem hgsCount_eq_zero_CpCubed (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    hgsCount G (CpCubed p) = 0 :=
  hgsCount_eq_zero_of_isEmpty (isEmpty_regSub_CpCubed p hp hC hM)

/-- The brace count for type `C_p³` vanishes outside the two groups in Step 9. -/
theorem eTilde_eq_zero_CpCubed (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    eTilde G (CpCubed p) = 0 :=
  eTilde_eq_zero_of_isEmpty (isEmpty_regSub_CpCubed p hp hC hM)

private lemma rho_zpow (n : ℤ) : pt p 1 0 0 ^ n = pt p (n : ZMod p) 0 0 := by
  change (Multiplicative.ofAdd (1 : ZMod p) ^ n, Multiplicative.ofAdd (0 : ZMod p) ^ n,
    Multiplicative.ofAdd (0 : ZMod p) ^ n) =
      (Multiplicative.ofAdd (n : ZMod p), Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)
  simp [← ofAdd_zsmul, zsmul_eq_mul]

private lemma map_fixed_line (hp : 2 < p) {q q' : Cp2xCpParam p}
    (hq' : q'.val.2.2.1 ≠ q'.val.2.2.2.1 ∨ detD p q' ≠ 0) {α : MulAut (CpCubed p)}
    (hmap : famOne p hp q' = (famOne p hp q).map (autConjHom α))
    {L : Subgroup (CpCubed p)} (hL : Nat.card L = p) (hfix : FixesLine p L (famOne p hp q)) :
    L.map α.toMonoidHom = lineZ p := by
  apply eq_lineZ_of_fixesLine p hp q' hq'
  · rw [← Nat.card_congr (L.equivMapOfInjective _ α.injective).toEquiv, hL]
  · rw [hmap]
    exact fixesLine_map p α hfix

private lemma autConj_of_famOneConj (hp : 2 < p) {q q' : Cp2xCpParam p}
    (h : FamOneConj p hp q q') : AutConj (CpCubed p) (famOne p hp q) (famOne p hp q') := by
  obtain ⟨g, _, _, _, _, _, hmap⟩ := h
  exact ⟨autCpCubed p g, hmap⟩

private lemma famOneConj_of_autConj (hp : 2 < p) {q q' : Cp2xCpParam p}
    (hq' : q'.val.2.2.1 ≠ q'.val.2.2.2.1 ∨ detD p q' ≠ 0)
    (h : AutConj (CpCubed p) (famOne p hp q) (famOne p hp q')) : FamOneConj p hp q q' := by
  obtain ⟨α, hmap⟩ := h
  obtain ⟨g, rfl⟩ := (autCpCubed p).surjective α
  have hZ := map_fixed_line p hp hq' hmap (card_lineZ p) (fixesLine_lineZ_famOne p hp q)
  have hρ : autCpCubed p g (pt p 1 0 0) ∈ lineZ p := by
    rw [← hZ]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers _)
  obtain ⟨n, hn⟩ := hρ
  obtain ⟨e, X, f₁, f₂, hg⟩ := eq_stabMat_of_map_rho p g _ (hn.symm.trans (rho_zpow p n))
  exact ⟨g, e, X, f₁, f₂, hg, hmap⟩

private lemma exists_family_type (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (H : RegSub G (CpCubed p)) : ∃ q : Cp2xCpParam p,
    Nonempty (famOne p (Nat.lt_of_succ_lt hp) q ≃* G) ∧
      AutConj (CpCubed p) H.val (famOne p (Nat.lt_of_succ_lt hp) q) := by
  obtain ⟨q, α, hmap⟩ := exists_autConj_famOne p (Nat.lt_of_succ_lt hp) H.property.1
  obtain ⟨e⟩ := H.property.2
  refine ⟨q, ⟨?_⟩, ⟨α, hmap⟩⟩
  rw [hmap]
  exact (H.val.equivMapOfInjective _ (autConjHom_injective α)).symm.trans e

private lemma autConj_of_quot_eq {G : Type*} [Group G] [Finite G]
    {H K : RegSub G (CpCubed p)}
    (h : Quot.mk (fun H K : RegSub G (CpCubed p) => AutConj (CpCubed p) H.val K.val) H =
      Quot.mk _ K) : AutConj (CpCubed p) H.val K.val := by
  exact (equivalence_autConj.comap (fun H : RegSub G (CpCubed p) => H.val)).eqvGen_iff.mp
    (Quot.eq.mp h)

/-- Step 17: the non-abelian brace count is the count of the stabiliser orbits. -/
theorem eTilde_M1_CpCubed_eq (hp : 3 < p) : eTilde (M1 p) (CpCubed p) = 2 * p + 1 := by
  let hp' := Nat.lt_of_succ_lt hp
  let Q := {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1}
  let rep (q : Q) : RegSub (M1 p) (CpCubed p) :=
    ⟨famOne p hp' q.val, famOne_isRegular p hp' q.val, famOne_iso_M1 p hp q.val q.property⟩
  let f := Quot.map
    (ra := fun q q' : Q => FamOneConj p hp' q.val q'.val)
    (rb := fun H K : RegSub (M1 p) (CpCubed p) => AutConj (CpCubed p) H.val K.val)
    rep (fun {_ _} h => autConj_of_famOneConj p hp' h)
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm.trans
    (card_famOneOrbits_of_ne p hp')
  · intro x y
    refine Quot.induction_on₂ x y ?_
    intro q q' h
    exact Quot.sound (famOneConj_of_autConj p hp' (Or.inl q'.property) (autConj_of_quot_eq p h))
  · apply Quot.ind
    intro H
    obtain ⟨q, hq, h⟩ := exists_family_type p hp H
    refine ⟨Quot.mk _ ⟨q, (famOne_iso_iff p hp q).2.mp hq⟩, ?_⟩
    symm
    apply Quot.sound
    exact h

private def diagonal (a t : ZMod p) : Cp2xCpParam p := ⟨(a, 0, 0, 0, t), zero_mul _⟩

private def shear (c : ZMod p) : Cp2xCpParam p := ⟨(0, 1, c, c, 0), mul_zero _⟩

private lemma diagonalize (hp : 2 < p) {q : Cp2xCpParam p} (hb : q.val.2.1 = 0)
    (hcs : q.val.2.2.1 = q.val.2.2.2.1) (hq : q ≠ diagonal p 0 0)
    {u : ZMod p} (hu : u ≠ 0) :
    FamOneConj p hp q (diagonal p 1 (detD p q * u ^ 2)) := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b = 0 at hb
  change c = s at hcs
  subst b s
  let q : Cp2xCpParam p := ⟨(a, 0, c, c, t), hbt⟩
  have hnalt : ¬ IsAlt p q := by
    rintro ⟨ha, ht, hc⟩
    change a = 0 at ha
    change t = 0 at ht
    have hc' : c = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * c = 0 by
      change c + c = 0 at hc
      linear_combination hc)).resolve_left (two_ne_zero_zmod p hp)
    exact hq (Subtype.ext (by simp [diagonal, ha, ht, hc']))
  obtain ⟨x, y, hε⟩ := exists_form_diag_ne_zero p q hnalt
  let ε := formEval p q x y x y
  -- The second basis vector is orthogonal to the first, with determinant ε * u.
  let w₁ := -(c * x + t * y) * u
  let w₂ := (a * x + c * y) * u
  have hdet : x * w₂ - w₁ * y = ε * u := by simp [w₁, w₂, ε, formEval, q]; ring
  have h₁ : formEval p q x y w₁ w₂ = 0 := by simp [w₁, w₂, formEval, q]; ring
  have h₂ : formEval p q w₁ w₂ x y = 0 := by simp [w₁, w₂, formEval, q]; ring
  have h₃ : formEval p q w₁ w₂ w₁ w₂ = ε * (detD p q * u ^ 2) := by
    simp [w₁, w₂, ε, formEval, detD, q]
    ring
  let e := Units.mk0 ε⁻¹ (inv_ne_zero hε)
  obtain ⟨X, hD⟩ := formMat_conj_of_cols p e (hdet.symm ▸ mul_ne_zero hε hu)
    q (diagonal p 1 (detD p q * u ^ 2)) (by
      rw [formMat_mul_cols, h₁, h₂, h₃]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [formMat, diagonal, e, ε, ← mul_assoc, inv_mul_cancel₀ hε])
  exact famOneConj_form p hp e X rfl rfl hD

private lemma normalize_shear (hp : 2 < p) {q : Cp2xCpParam p} (hb : q.val.2.1 ≠ 0)
    (hcs : q.val.2.2.1 = q.val.2.2.2.1) (e : (ZMod p)ˣ) :
    FamOneConj p hp q (shear p (e * q.val.2.1 * q.val.2.2.1)) := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b ≠ 0 at hb
  change c = s at hcs
  have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
  subst s t
  let bU := Units.mk0 b hb
  convert famOneConj_lower p hp e 1 bU⁻¹ 0 0 (-(e : ZMod p) * a / b) a b c c using 1
  apply Subtype.ext
  simp [lowerParam, shear, bU, hb]

private lemma shear_zero_conj (hp : 2 < p) :
    AutConj (CpCubed p) (famOne p hp (shear p 0)) (famOne p hp (diagonal p 1 0)) := by
  -- Swapping ρ and τ moves the image of the rank-one action to Z.
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod p))
    (by simp [Matrix.det_fin_three])
  let α := autCpCubed p g
  have hα (z x y : ZMod p) : α (pt p z x y) = pt p y x z := by
    rw [show α = autCpCubed p g from rfl, pt, autCpCubed_apply, pt]
    apply congrArg (vecCpCubed p)
    funext i
    fin_cases i <;> simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨α, (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm⟩
  · rintro _ ⟨⟨v, β⟩, hv, rfl⟩
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p v
    have hβ : β = triAut p 0 x 0 := by simpa [lamOne, shear] using
      (mem_famOne p hp (shear p 0) z x y β).mp hv
    change autConjHom α ⟨pt p z x y, β⟩ ∈ famOne p hp (diagonal p 1 0)
    rw [autConjHom_apply, hβ, hα, mem_famOne]
    refine (mul_inv_eq_iff_eq_mul).mpr (MulEquiv.ext fun u => ?_)
    obtain ⟨z', x', y', rfl⟩ := exists_eq_pt p u
    simp [lamOne, diagonal, MulAut.mul_apply, triAut_apply, hα]
  · change Nat.card (famOne p hp (diagonal p 1 0)) ≤
      Nat.card ((famOne p hp (shear p 0)).map (autConjHom α))
    rw [card_eq_of_isRegular (famOne_isRegular p hp _),
      card_eq_of_isRegular (isRegular_map_autConjHom α (famOne_isRegular p hp _))]

/-- Two nonzero elements of the same square class differ by a nonzero square. -/
theorem square_ratio {a d : ZMod p} (ha : a ≠ 0) (hd : d ≠ 0)
    (h : IsSquare a ↔ IsSquare d) : ∃ u : ZMod p, u ≠ 0 ∧ d = a * u ^ 2 := by
  have hχ : quadraticChar (ZMod p) d = quadraticChar (ZMod p) a := by
    simp [quadraticChar_apply, quadraticCharFun, hd, ha, h]
  have hs : IsSquare (d / a) := (quadraticChar_one_iff_isSquare (div_ne_zero hd ha)).mp (by
    have hm := map_mul (quadraticChar (ZMod p)) (d / a) a
    rw [div_mul_cancel₀ _ ha, hχ] at hm
    exact mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp ha)
      (hm.symm.trans (one_mul _).symm))
  obtain ⟨u, hu⟩ := hs.exists_sq
  exact ⟨u, fun h₀ => (div_ne_zero hd ha) (by simp [hu, h₀]),
    by simpa [mul_comm] using (div_eq_iff ha).mp hu⟩

private lemma diagonal_zero_to_unique (hp : 2 < p) (a : ZMod p) {q : Cp2xCpParam p}
    (hq : detD p q ≠ 0) :
    ¬ AutConj (CpCubed p) (famOne p hp (diagonal p a 0)) (famOne p hp q) := by
  rintro ⟨α, hmap⟩
  let τ := pt p 0 0 1
  have hτ1 : τ ≠ 1 := by
    simp [τ, show (1 : CpCubed p) = pt p 0 0 0 from rfl, pt_inj]
  have hτ : FixesLine p (Subgroup.zpowers τ) (famOne p hp (diagonal p a 0)) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [map_zpow]
      exact Subgroup.zpow_mem _ ((mem_famOne p hp _ 0 0 1 1).mpr
        (by simp [lamOne, diagonal, triAut_zero])) _
    · rintro ⟨v, β⟩ hv
      obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p v
      obtain rfl := (mem_famOne p hp _ z x y β).mp hv
      change (triAut p _ _ _) (τ ^ n) = _
      rw [map_zpow]
      simp [τ, triAut_apply, diagonal, lamOne]
  have heq := Subgroup.map_injective α.injective
    ((map_fixed_line p hp (Or.inr hq) hmap (card_zpowers_point p hτ1) hτ).trans
      (map_fixed_line p hp (Or.inr hq) hmap (card_lineZ p) (fixesLine_lineZ_famOne p hp _)).symm)
  have hmem : τ ∈ lineZ p := heq ▸ Subgroup.mem_zpowers τ
  obtain ⟨n, hn⟩ := hmem
  exact zero_ne_one ((pt_inj p).mp ((rho_zpow p n).symm.trans hn)).2.2

private lemma translation_ne_diagonal (hp : 2 < p) :
    ¬ AutConj (CpCubed p) (famOne p hp (diagonal p 0 0)) (famOne p hp (diagonal p 1 0)) := by
  rintro ⟨α, hmap⟩
  have hm : (⟨pt p 0 1 0, triAut p 1 0 0⟩ : Hol (CpCubed p)) ∈
      famOne p hp (diagonal p 1 0) :=
    (mem_famOne p hp _ 0 1 0 _).mpr (by simp [lamOne, diagonal])
  rw [hmap] at hm
  obtain ⟨⟨v, β⟩, hv, he⟩ := hm
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p v
  have hβ : β = 1 := by
    simpa [lamOne, diagonal, triAut_zero] using (mem_famOne p hp _ z x y β).mp hv
  change autConjHom α ⟨pt p z x y, β⟩ = _ at he
  have hr : 1 = triAut p 1 0 0 := by
    simpa [autConjHom_apply, hβ] using congrArg SemidirectProduct.right he
  rw [← triAut_zero p, triAut_inj] at hr
  exact zero_ne_one hr.1

private lemma diagonal_ne_shear (hp : 2 < p) (d : ZMod p) :
    ¬ AutConj (CpCubed p) (famOne p hp (diagonal p 1 d)) (famOne p hp (shear p 1)) :=
  fun h => one_ne_zero ((b_eq_zero_iff_conj p hp
    (famOneConj_of_autConj p hp (Or.inr (by simp [detD, shear])) h)).mp rfl)

private lemma diagonal_ne_nonsquare (hp : 2 < p) {d : ZMod p} (hd : ¬ IsSquare d) :
    ¬ AutConj (CpCubed p) (famOne p hp (diagonal p 1 1)) (famOne p hp (diagonal p 1 d)) := by
  intro h
  have hd0 : d ≠ 0 := fun h₀ => hd (h₀.symm ▸ IsSquare.zero)
  obtain ⟨g, e, X, f₁, f₂, hg, hmap⟩ :=
    famOneConj_of_autConj p hp (Or.inr (by simpa [detD, diagonal] using hd0)) h
  have hD := (famOne_map_iff_formMat p hp hg _ _ rfl rfl).mp hmap
  have he : X.val.det ^ 2 * d = (e : ZMod p) ^ 2 := by
    simpa [detD, diagonal] using form_det_of_mat p hD
  apply hd
  refine ⟨(e : ZMod p) / X.val.det, ?_⟩
  rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero _ (Matrix.isUnits_det_units X).ne_zero), mul_comm]
  exact he

private def abelianRep (d : ZMod p) : Fin 5 → Cp2xCpParam p :=
  ![diagonal p 0 0, diagonal p 1 0, diagonal p 1 1, diagonal p 1 d, shear p 1]

private lemma abelianRep_distinct (hp : 2 < p) {d : ZMod p} (hd : ¬ IsSquare d)
    {i j : Fin 5} (h : AutConj (CpCubed p) (famOne p hp (abelianRep p d i))
      (famOne p hp (abelianRep p d j))) : i = j := by
  have hd0 : d ≠ 0 := fun h₀ => hd (h₀.symm ▸ IsSquare.zero)
  suffices forward : ∀ i j : Fin 5, i < j → ¬ AutConj (CpCubed p)
      (famOne p hp (abelianRep p d i)) (famOne p hp (abelianRep p d j)) by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (forward i j hij h).elim
    · exact hij
    · exact (forward j i hij (equivalence_autConj.symm h)).elim
  intro i j hij h
  have hdiag (t : ZMod p) (ht : t ≠ 0) : detD p (diagonal p 1 t) ≠ 0 := by
    simpa [detD, diagonal] using ht
  have hshear : detD p (shear p 1) ≠ 0 := by simp [detD, shear]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · exact translation_ne_diagonal p hp h
  · exact diagonal_zero_to_unique p hp 0 (hdiag 1 one_ne_zero) h
  · exact diagonal_zero_to_unique p hp 0 (hdiag d hd0) h
  · exact diagonal_zero_to_unique p hp 0 hshear h
  · exact diagonal_zero_to_unique p hp 1 (hdiag 1 one_ne_zero) h
  · exact diagonal_zero_to_unique p hp 1 (hdiag d hd0) h
  · exact diagonal_zero_to_unique p hp 1 hshear h
  · exact diagonal_ne_nonsquare p hp hd h
  · exact diagonal_ne_shear p hp 1 h
  · exact diagonal_ne_shear p hp d h

private lemma abelianRep_complete (hp : 2 < p) {d : ZMod p} (hd : ¬ IsSquare d)
    {q : Cp2xCpParam p} (hcs : q.val.2.2.1 = q.val.2.2.2.1) :
    ∃ i, AutConj (CpCubed p) (famOne p hp q) (famOne p hp (abelianRep p d i)) := by
  have hd0 : d ≠ 0 := fun h₀ => hd (h₀.symm ▸ IsSquare.zero)
  by_cases hb : q.val.2.1 = 0
  · by_cases hq : q = diagonal p 0 0
    · subst q
      exact ⟨0, equivalence_autConj.refl _⟩
    by_cases hΔ : detD p q = 0
    · refine ⟨1, autConj_of_famOneConj p hp ?_⟩
      simpa [abelianRep, hΔ] using diagonalize p hp hb hcs hq (u := 1) one_ne_zero
    by_cases hs : IsSquare (detD p q)
    · obtain ⟨u, hu, he⟩ := square_ratio p hΔ (d := 1) one_ne_zero
        (iff_of_true hs IsSquare.one)
      refine ⟨2, autConj_of_famOneConj p hp ?_⟩
      simpa [abelianRep, ← he] using diagonalize p hp hb hcs hq hu
    · obtain ⟨u, hu, he⟩ := square_ratio p hΔ hd0 (iff_of_false hs hd)
      refine ⟨3, autConj_of_famOneConj p hp ?_⟩
      simpa [abelianRep, ← he] using diagonalize p hp hb hcs hq hu
  · by_cases hc : q.val.2.2.1 = 0
    · refine ⟨1, equivalence_autConj.trans (autConj_of_famOneConj p hp ?_) (shear_zero_conj p hp)⟩
      simpa [hc] using normalize_shear p hp hb hcs 1
    · let e := Units.mk0 (q.val.2.1 * q.val.2.2.1)⁻¹ (inv_ne_zero (mul_ne_zero hb hc))
      have he : (e : ZMod p) * q.val.2.1 * q.val.2.2.1 = 1 := by
        rw [mul_assoc]
        exact inv_mul_cancel₀ (mul_ne_zero hb hc)
      refine ⟨4, autConj_of_famOneConj p hp ?_⟩
      simpa [abelianRep, he] using normalize_shear p hp hb hcs e

/-- Step 18: the abelian brace classes of type `C_p³` have five representatives. -/
theorem eTilde_CpCubed_CpCubed_eq (hp : 3 < p) : eTilde (CpCubed p) (CpCubed p) = 5 := by
  let hp' := Nat.lt_of_succ_lt hp
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  let rep (i : Fin 5) : RegSub (CpCubed p) (CpCubed p) :=
    ⟨famOne p hp' (abelianRep p d i), famOne_isRegular p hp' _,
      famOne_iso_CpCubed p hp _ (by fin_cases i <;> rfl)⟩
  let f (i : Fin 5) := Quot.mk (fun H K : RegSub (CpCubed p) (CpCubed p) =>
    AutConj (CpCubed p) H.val K.val) (rep i)
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm.trans (Nat.card_fin _)
  · intro i j h
    exact abelianRep_distinct p hp' hd (autConj_of_quot_eq p h)
  · apply Quot.ind
    intro H
    obtain ⟨q, hq, h⟩ := exists_family_type p hp H
    obtain ⟨i, hi⟩ := abelianRep_complete p hp' hd ((famOne_iso_iff p hp q).1.mp hq)
    refine ⟨i, ?_⟩
    symm
    apply Quot.sound
    exact equivalence_autConj.trans h hi

end SkewBraces.OrderP3


