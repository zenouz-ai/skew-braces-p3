import SkewBraces.HolM1
import SkewBraces.LinesCpCubed

set_option linter.style.header false

/-!
# Counts for the additive group M₁

Regular subgroups of type `M₁` are those in `C_p³ ⋊ A`. Those that fix `Z` are counted
by the line count of node 9; the others are the conjugates of family II under `A`.
-/

namespace SkewBraces.OrderP3

open Matrix.GeneralLinearGroup (det)
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private theorem det_stabMat (e : (ZMod p)ˣ) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p) :
    (stabMat p e X f₁ f₂).det = (e : ZMod p) * X.val.det := by
  simp [stabMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring

/-- Step 4: a regular subgroup that fixes `Z` lies in `C_p³ ⋊ A`. -/
theorem le_holSubgroup_autM1Lin {H : Subgroup (Hol (CpCubed p))} (hH : IsRegular H)
    (hZ : FixesLine p (lineZ p) H) : H ≤ holSubgroup (autM1Lin p) := by
  intro h hh
  rw [mem_holSubgroup]
  obtain ⟨g, hg⟩ := (autCpCubed p).surjective h.right
  have hfix : autCpCubed p g (pt p 1 0 0) = pt p 1 0 0 := by
    rw [hg]; exact ((fixes_zpowers p _ _).mp hZ).2 h hh
  obtain ⟨e, X, f₁, f₂, hmat⟩ := eq_stabMat_of_map_rho p g 1 hfix
  have he : (e : ZMod p) = 1 := by
    simpa using ((pt_inj p).mp ((stabMat_apply p hmat 1 0 0).symm.trans hfix)).1
  have hd : g.val.det = 1 := by
    have := det_right_one p hH ⟨h, hh⟩
    rw [← hg, MulEquiv.symm_apply_apply] at this
    exact congrArg Units.val this
  have hX : X.val.det = 1 := by
    rw [hmat, det_stabMat, he, one_mul] at hd; exact hd
  have he1 : e = 1 := Units.ext he
  have hdetX : det X = 1 :=
    Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply, hX, Units.val_one])
  rw [← hg, mem_autM1Lin]
  exact ⟨X, f₁, f₂, by rw [hmat, he1, hdetX]⟩

private theorem uniSub_le_autM1Lin : uniSub p ≤ autM1Lin p := by
  intro α hα
  obtain ⟨a, b, c, rfl⟩ := hα
  exact triAut_mem_autM1Lin p b c a

/-- Step 4: a regular subgroup of `C_p³ ⋊ A` is conjugate under `A` to one in family I or II. -/
theorem exists_autM1Lin_map_eq_fam (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hA : H ≤ holSubgroup (autM1Lin p)) :
    ∃ α ∈ autM1Lin p, (∃ q, H.map (autConjHom α) = famOne p hp q) ∨
      ∃ k r q w, H.map (autConjHom α) = famTwo p hp k r q w := by
  have hpg : IsPGroup p H :=
    IsPGroup.iff_card.mpr ⟨3, (card_eq_of_isRegular hH).trans (card_CpCubed p)⟩
  let R : Subgroup (autM1Lin p) := (H.map SemidirectProduct.rightHom).comap (autM1Lin p).subtype
  have hRp : IsPGroup p R := (hpg.map _).comap_subtype
  let P : Sylow p (autM1Lin p) := (uniSylow p).subtype (uniSub_le_autM1Lin p)
  obtain ⟨Q, hRQ⟩ := hRp.exists_le_sylow
  obtain ⟨α, hα⟩ := MulAction.exists_smul_eq (autM1Lin p) Q P
  let β : MulAut (CpCubed p) := α
  have htri : ∀ h ∈ H.map (autConjHom β), ∃ A B C, h.right = triAut p A B C := by
    intro h hh
    obtain ⟨h₀, hh₀, rfl⟩ := Subgroup.mem_map.mp hh
    have hr : h₀.right ∈ autM1Lin p := mem_holSubgroup.mp (hA hh₀)
    have hR : (⟨h₀.right, hr⟩ : autM1Lin p) ∈ R := ⟨h₀, hh₀, rfl⟩
    have hQ : (⟨h₀.right, hr⟩ : autM1Lin p) ∈ Q := hRQ hR
    have hconj : α * ⟨h₀.right, hr⟩ * α⁻¹ ∈ (P : Set (autM1Lin p)) := by
      have hs : MulAut.conj α ⟨h₀.right, hr⟩ ∈ ((α • Q : Sylow p (autM1Lin p)) : Set _) := by
        rw [Sylow.coe_smul]
        exact Set.smul_mem_smul_set hQ
      rwa [hα] at hs
    have huni : β * h₀.right * β⁻¹ ∈ uniSub p := hconj
    obtain ⟨a, b, c, habc⟩ := huni
    refine ⟨b, c, a, ?_⟩
    rw [autConjHom_apply]
    exact habc.trans (by simp [triAut])
  exact ⟨β, α.property, exists_fam_of_isRegular p hp (isRegular_map_autConjHom β hH) htri⟩

/-- `A` preserves `Z`. -/
theorem map_lineZ_of_mem_autM1Lin {α : MulAut (CpCubed p)} (hα : α ∈ autM1Lin p) :
    (lineZ p).map α.toMonoidHom = lineZ p := by
  obtain ⟨g, rfl⟩ := (autCpCubed p).surjective α
  obtain ⟨X, f₁, f₂, hg⟩ := (mem_autM1Lin p g).mp hα
  have him : autCpCubed p g (pt p 1 0 0) = pt p (det X : ZMod p) 0 0 := by
    simpa using stabMat_apply p hg 1 0 0
  have hne : pt p (det X : ZMod p) 0 0 ≠ 1 := fun h =>
    Units.ne_zero (det X) ((pt_inj p).mp h).1
  have hmem : pt p (det X : ZMod p) 0 0 ∈ lineZ p := by
    refine ⟨((det X : ZMod p).val : ℤ), ?_⟩
    change pt p 1 0 0 ^ ((det X : ZMod p).val : ℤ) = _
    rw [zpow_natCast, point_pow, ZMod.natCast_zmod_val, mul_one, mul_zero]
  rw [lineZ, MonoidHom.map_zpowers]
  change Subgroup.zpowers (autCpCubed p g (pt p 1 0 0)) = _
  rw [him]
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
    (by rw [← lineZ, card_lineZ, card_zpowers_point p hne])

private def swapX (j : ZMod p) : GL (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, j] (by simp [Matrix.det_fin_two])

private noncomputable def lineMat : Option (ZMod p) → GL (Fin 3) (ZMod p)
  | none => 1
  | some j => (exists_stabMat p (det (swapX p j)) (swapX p j) 0 0).choose

private theorem lineMat_none : (lineMat p none).val = stabMat p 1 1 0 0 := one_eq_stabMat p

private theorem lineMat_some (j : ZMod p) :
    (lineMat p (some j)).val = stabMat p (det (swapX p j)) (swapX p j) 0 0 :=
  (exists_stabMat p _ _ _ _).choose_spec

private noncomputable def lineAut (i : Option (ZMod p)) : MulAut (CpCubed p) :=
  autCpCubed p (lineMat p i)

private theorem lineAut_mem (i : Option (ZMod p)) : lineAut p i ∈ autM1Lin p := by
  cases i with
  | none => exact (mem_autM1Lin p _).mpr ⟨1, 0, 0, by rw [lineMat_none, map_one]⟩
  | some j => exact (mem_autM1Lin p _).mpr ⟨swapX p j, 0, 0, lineMat_some p j⟩

private theorem lineAut_none : lineAut p none = 1 := map_one _

private theorem lineAut_some (j z x y : ZMod p) :
    lineAut p (some j) (pt p z x y) = pt p (-z) y (x + j * y) := by
  simp only [lineAut]
  rw [stabMat_apply p (lineMat_some p j)]
  simp [swapX, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

/-- Every element of `A` is some `lineAut p i` times an element with lower triangular `X`. -/
private theorem exists_line_decomp {β : MulAut (CpCubed p)} (hβ : β ∈ autM1Lin p) :
    ∃ i, ∃ (g : GL (Fin 3) (ZMod p)) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p),
      β = lineAut p i * autCpCubed p g ∧ g.val = stabMat p (det X) X f₁ f₂ ∧ X.val 0 1 = 0 := by
  obtain ⟨g, X, f₁, f₂, hg, rfl⟩ := hβ
  by_cases h01 : X.val 0 1 = 0
  · exact ⟨none, g, X, f₁, f₂, by rw [lineAut_none, one_mul], hg, h01⟩
  let α := lineAut p (some (X.val 1 1 / X.val 0 1))
  obtain ⟨g', X', f₁', f₂', hg', hγ⟩ : α⁻¹ * autCpCubed p g ∈ autM1Lin p :=
    mul_mem (inv_mem (lineAut_mem p _)) ⟨g, X, f₁, f₂, hg, rfl⟩
  refine ⟨some _, g', X', f₁', f₂', eq_mul_of_inv_mul_eq hγ, hg', ?_⟩
  have him : autCpCubed p g' (pt p 0 0 1) = pt p (-f₂) 0 (X.val 0 1) := by
    apply α.injective
    rw [← hγ, ← MulAut.mul_apply, mul_inv_cancel_left, stabMat_apply p hg, lineAut_some]
    simp [h01]
  rw [stabMat_apply p hg'] at him
  simpa using ((pt_inj p).mp him).2.1

private theorem famTwo_map_of_X01_zero (hp : 2 < p) {g : GL (Fin 3) (ZMod p)}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p}
    (hg : g.val = stabMat p (det X) X f₁ f₂) (h01 : X.val 0 1 = 0)
    (k : (ZMod p)ˣ) (r q w : ZMod p) :
    ∃ k' r' q' w',
      (famTwo p hp k r q w).map (autConjHom (autCpCubed p g)) = famTwo p hp k' r' q' w' := by
  obtain ⟨l, n, hdet, hgL⟩ := lower_eq_of_X01 p hg h01
  rw [hdet, Units.val_mul] at hgL
  exact ⟨_, _, _, _, famTwo_map_lower p hp l n (X.val 1 0) f₁ f₂ hgL k r q w⟩

private theorem eq_of_lineAut_tau {i j : Option (ZMod p)} {z c : ZMod p}
    (hc : c ≠ 0) (h : lineAut p i (pt p 0 0 1) = lineAut p j (pt p z 0 c)) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      rw [lineAut_none, lineAut_some] at h
      exact (hc ((pt_inj p).mp h).2.1.symm).elim
  | some a =>
    cases j with
    | none =>
      rw [lineAut_none, lineAut_some] at h
      exact (one_ne_zero ((pt_inj p).mp h).2.1).elim
    | some b =>
      rw [lineAut_some, lineAut_some] at h
      obtain ⟨-, hx, hy⟩ := (pt_inj p).mp h
      have hc1 : c = 1 := hx.symm
      rw [hc1] at hy
      exact congrArg some (by simpa using hy)

private theorem lineAut_inv_mul_eq {i j : Option (ZMod p)} {g : GL (Fin 3) (ZMod p)}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p}
    (hij : (lineAut p j)⁻¹ * lineAut p i = autCpCubed p g)
    (hg : g.val = stabMat p (det X) X f₁ f₂) (h01 : X.val 0 1 = 0) : i = j := by
  have h11 : X.val 1 1 ≠ 0 := fun h =>
    (Matrix.isUnits_det_units X).ne_zero (by simp [Matrix.det_fin_two, h, h01])
  refine eq_of_lineAut_tau p (z := f₂) h11 ?_
  rw [inv_mul_eq_iff_eq_mul.mp hij, MulAut.mul_apply, stabMat_apply p hg]
  simp [h01]

private noncomputable def famTwoConj (hp : 2 < p)
    (v : Option (ZMod p) × (ZMod p)ˣ × ZMod p × ZMod p × ZMod p) :
    Subgroup (Hol (CpCubed p)) :=
  (famTwo p hp v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2).map (autConjHom (lineAut p v.1))

private theorem famTwoConj_injective (hp : 2 < p) : Function.Injective (famTwoConj p hp) := by
  rintro ⟨i, k, r, q, w⟩ ⟨j, k', r', q', w'⟩ he
  have hmap : famTwo p hp k' r' q' w' =
      (famTwo p hp k r q w).map (autConjHom ((lineAut p j)⁻¹ * lineAut p i)) := by
    have := congrArg (Subgroup.map (autConjHom (lineAut p j)⁻¹)) he
    simp only [famTwoConj, Subgroup.map_map, ← autConjHom_mul] at this
    rw [inv_mul_cancel, autConjHom_one, Subgroup.map_id] at this
    exact this.symm
  obtain ⟨g, X, f₁, f₂, hg, hgα⟩ : (lineAut p j)⁻¹ * lineAut p i ∈ autM1Lin p :=
    mul_mem (inv_mem (lineAut_mem p j)) (lineAut_mem p i)
  have h01 : X.val 0 1 = 0 := X01_of_famTwo_map p hp hg (hgα ▸ hmap)
  have hij : i = j := lineAut_inv_mul_eq p hgα hg h01
  subst j
  have hfam : famTwo p hp k r q w = famTwo p hp k' r' q' w' := by
    rw [hmap, inv_mul_cancel, autConjHom_one, Subgroup.map_id]
  have hinj := famTwo_injective p hp (a₁ := (k, r, q, w)) (a₂ := (k', r', q', w')) hfam
  cases hinj
  rfl

/-- Family I lies in `C_p³ ⋊ A`. -/
theorem famOne_le_autM1Lin (hp : 2 < p) (q : Cp2xCpParam p) :
    famOne p hp q ≤ holSubgroup (autM1Lin p) :=
  le_holSubgroup_autM1Lin p (famOne_isRegular p hp q) (fixesLine_lineZ_famOne p hp q)

/-- Family II lies in `C_p³ ⋊ A`. -/
theorem famTwo_le_autM1Lin (hp : 2 < p) (k : (ZMod p)ˣ) (r q w : ZMod p) :
    famTwo p hp k r q w ≤ holSubgroup (autM1Lin p) := by
  rintro ⟨u, α⟩ hh
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  rw [mem_holSubgroup, (mem_famTwo p hp k r q w z x y α).mp hh]
  exact triAut_mem_autM1Lin p _ _ _

private theorem map_le_hol_autM1Lin {α : MulAut (CpCubed p)} (hα : α ∈ autM1Lin p)
    {H : Subgroup (Hol (CpCubed p))} (hH : H ≤ holSubgroup (autM1Lin p)) :
    H.map (autConjHom α) ≤ holSubgroup (autM1Lin p) := by
  rintro _ ⟨h, hh, rfl⟩
  rw [mem_holSubgroup, autConjHom_apply]
  exact (autM1Lin p).mul_mem ((autM1Lin p).mul_mem hα (hH hh)) ((autM1Lin p).inv_mem hα)

private theorem famTwoConj_not_fixesZ (hp : 2 < p)
    (v : Option (ZMod p) × (ZMod p)ˣ × ZMod p × ZMod p × ZMod p) :
    ¬ FixesLine p (lineZ p) (famTwoConj p hp v) := by
  intro h
  rw [← map_lineZ_of_mem_autM1Lin p (lineAut_mem p v.1)] at h
  exact famTwo_not_fixesZ p hp _ _ _ _
    ((fixes_map_iff p (lineAut p v.1) (lineZ p) _).mp h)

private theorem exists_famTwoConj_of_not_fixesZ (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hA : H ≤ holSubgroup (autM1Lin p))
    (hZ : ¬ FixesLine p (lineZ p) H) :
    ∃ v, H = famTwoConj p hp v := by
  obtain ⟨α, hα, hfam⟩ := exists_autM1Lin_map_eq_fam p hp hH hA
  rcases hfam with ⟨q, hq⟩ | ⟨k, r, q, w, hq⟩
  · refine (hZ ?_).elim
    have hfix := fixesLine_map p α⁻¹ (hq ▸ fixesLine_lineZ_famOne p hp q)
    rwa [map_aut_inv, map_lineZ_of_mem_autM1Lin p ((autM1Lin p).inv_mem hα)] at hfix
  · obtain ⟨i, g, X, f₁, f₂, hβ, hg, h01⟩ :=
      exists_line_decomp p ((autM1Lin p).inv_mem hα)
    obtain ⟨k', r', q', w', hγmap⟩ := famTwo_map_of_X01_zero p hp hg h01 k r q w
    refine ⟨(i, k', r', q', w'), ?_⟩
    have hH' : H = (famTwo p hp k r q w).map (autConjHom α⁻¹) := by
      rw [← hq, Subgroup.map_map, ← autConjHom_mul, inv_mul_cancel, autConjHom_one, Subgroup.map_id]
    rw [hH', hβ, autConjHom_mul, ← Subgroup.map_map, hγmap]
    rfl

private theorem card_famTwoConj (hp : 2 < p) :
    Nat.card {H : Subgroup (Hol (CpCubed p)) // ∃ v, H = famTwoConj p hp v} =
      (p + 1) * (p - 1) * p ^ 3 := by
  let f (v : Option (ZMod p) × (ZMod p)ˣ × ZMod p × ZMod p × ZMod p) :
      {H : Subgroup (Hol (CpCubed p)) // ∃ v, H = famTwoConj p hp v} :=
    ⟨famTwoConj p hp v, ⟨v, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun a b h => famTwoConj_injective p hp (Subtype.ext_iff.mp h),
      fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv.symm⟩⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_units, Nat.card_zmod]
  rw [show Nat.card (Option (ZMod p)) = p + 1 by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]]
  ring

/-- A regular subgroup of `C_p³ ⋊ A` isomorphic to `C_p³` fixes `Z`, provided all Family II
subgroups are isomorphic to `M₁`. -/
theorem fixesZ_of_iso_CpCubed (hp : 2 < p)
    (hfam : ∀ k r q w, Nonempty (famTwo p hp k r q w ≃* M1 p))
    {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hA : H ≤ holSubgroup (autM1Lin p))
    (hiso : Nonempty (H ≃* CpCubed p)) : FixesLine p (lineZ p) H := by
  by_contra hZ
  obtain ⟨v, rfl⟩ := exists_famTwoConj_of_not_fixesZ p hp hH hA hZ
  obtain ⟨e⟩ := hiso
  obtain ⟨f⟩ := hfam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  let e' := (famTwo p hp v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2).equivMapOfInjective
    (autConjHom (lineAut p v.1)) (autConjHom_injective _)
  exact (isEmpty_mulEquiv_CpCubed_M1 p).false (e.symm.trans (e'.symm.trans f))

/-- `e'(C_p³, M₁) = (p² + p − 1)p²`. -/
theorem ePrime_CpCubed_M1 (hp : 3 < p) :
    ePrime (CpCubed p) (M1 p) = (p ^ 2 + p - 1) * p ^ 2 := by
  obtain ⟨e, _⟩ := exists_regSub_M1_equiv p (Nat.lt_of_succ_lt hp) (CpCubed p)
  rw [ePrime]
  refine (Nat.card_congr e).trans ?_
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun H => ?_)).trans
    (card_regular_fixesLine p hp (card_lineZ p)).1
  exact ⟨fun hA => fixesZ_of_iso_CpCubed p (Nat.lt_of_succ_lt hp) (famTwo_iso_M1 p hp)
      H.property.1 hA H.property.2,
    fun hZ => le_holSubgroup_autM1Lin p H.property.1 hZ⟩

private theorem card_M1_fixesZ (hp : 3 < p) :
    Nat.card {H : RegSub (M1 p) (CpCubed p) //
      H.val ≤ holSubgroup (autM1Lin p) ∧ FixesLine p (lineZ p) H.val} =
      (p - 1) * (p ^ 2 + p - 1) * p ^ 2 := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun H => ?_)).trans
    (card_regular_fixesLine p hp (card_lineZ p)).2
  exact ⟨And.right, fun hZ => ⟨le_holSubgroup_autM1Lin p H.property.1 hZ, hZ⟩⟩

/-- Number of regular subgroups of `C_p³ ⋊ A` isomorphic to `M₁` that do not fix `Z`, provided all
Family II subgroups are isomorphic to `M₁`. -/
theorem card_M1_not_fixesZ (hp : 2 < p)
    (hfam : ∀ k r q w, Nonempty (famTwo p hp k r q w ≃* M1 p)) :
    Nat.card {H : RegSub (M1 p) (CpCubed p) //
      H.val ≤ holSubgroup (autM1Lin p) ∧ ¬ FixesLine p (lineZ p) H.val} =
      (p + 1) * (p - 1) * p ^ 3 := by
  let f (H : {H : RegSub (M1 p) (CpCubed p) //
      H.val ≤ holSubgroup (autM1Lin p) ∧ ¬ FixesLine p (lineZ p) H.val}) :
      {K : Subgroup (Hol (CpCubed p)) // ∃ v, K = famTwoConj p hp v} :=
    ⟨H.val.val, exists_famTwoConj_of_not_fixesZ p hp H.val.property.1 H.property.1 H.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro A B h; exact Subtype.ext (Subtype.ext (congrArg (fun K => K.val) h))
    · rintro ⟨K, v, rfl⟩
      have hreg := isRegular_map_autConjHom (lineAut p v.1)
        (famTwo_isRegular p hp v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
      have hiso : Nonempty (famTwoConj p hp v ≃* M1 p) :=
        (iso_invariant p _ _).mpr ⟨(hfam v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2).some⟩
      have hA : famTwoConj p hp v ≤ holSubgroup (autM1Lin p) :=
        map_le_hol_autM1Lin p (lineAut_mem p v.1)
          (famTwo_le_autM1Lin p hp v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
      exact ⟨⟨⟨_, hreg, hiso⟩, hA, famTwoConj_not_fixesZ p hp v⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans (card_famTwoConj p hp)

/-- `e'(M₁, M₁) = (2p³ − 3p + 1)p²`. -/
theorem ePrime_M1_M1 (hp : 3 < p) :
    ePrime (M1 p) (M1 p) = (2 * p ^ 3 - 3 * p + 1) * p ^ 2 := by
  obtain ⟨e, _⟩ := exists_regSub_M1_equiv p (Nat.lt_of_succ_lt hp) (M1 p)
  classical
  have : Finite (RegSub (M1 p) (CpCubed p)) := by unfold RegSub; infer_instance
  rw [ePrime, Nat.card_congr e, ← Nat.card_congr (Equiv.sumCompl fun
      H : {H : RegSub (M1 p) (CpCubed p) // H.val ≤ holSubgroup (autM1Lin p)} =>
        FixesLine p (lineZ p) H.val.val), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun H : RegSub (M1 p) (CpCubed p) =>
      FixesLine p (lineZ p) H.val), card_M1_fixesZ p hp,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun H : RegSub (M1 p) (CpCubed p) =>
      ¬ FixesLine p (lineZ p) H.val),
    card_M1_not_fixesZ p (Nat.lt_of_succ_lt hp) (famTwo_iso_M1 p hp)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
  ring_nf
  simp [Nat.mul_sub, Nat.sub_mul]
  ring_nf
  omega

/-- `e(C_p³, M₁) = (p³ − 1)(p² + p − 1)p²`. -/
theorem hgs_CpCubed_M1 (hp : 3 < p) :
    hgsCount (CpCubed p) (M1 p) = ((p : ℚ) ^ 3 - 1) * (p ^ 2 + p - 1) * p ^ 2 := by
  have hp₁ : 1 < p := (Fact.out : p.Prime).one_lt
  have he₁ : p ^ 3 - p = p * (p ^ 2 - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ']
  have he₂ : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ]
  have h₂ : 1 < p ^ 2 := one_lt_pow₀ hp₁ (by decide)
  have h₃ : 1 < p ^ 3 := one_lt_pow₀ hp₁ (by decide)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  have hp2 : (p : ℚ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h₂.ne')
  rw [hgsCount, card_mulAut_CpCubed, card_mulAut_M1 p (Nat.lt_of_succ_lt hp), he₁, he₂,
    ePrime_CpCubed_M1 p hp]
  push_cast [Nat.cast_sub hp₁.le, Nat.cast_sub h₂.le, Nat.cast_sub h₃.le,
    Nat.cast_sub (show 1 ≤ p ^ 2 + p by omega)]
  field_simp [hp0, hp1, hp2]

private theorem isEmpty_regSub_M1 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    IsEmpty (RegSub G (M1 p)) := by
  obtain ⟨e, _⟩ := exists_regSub_M1_equiv p (Nat.lt_of_succ_lt hp) G
  refine ⟨fun H => ?_⟩
  obtain ⟨f⟩ := (e H).val.property.2
  exact (mulEquiv_CpCubed_or_M1_of_isRegular p hp (e H).val.property.1).elim
    (fun h => hC ⟨f.symm.trans h.some⟩) (fun h => hM ⟨f.symm.trans h.some⟩)

/-- Proposition `prop:M1eprime`: `e'(G, M₁) = 0` when `G` is neither `C_p³` nor `M₁`. -/
theorem ePrime_eq_zero_M1 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    ePrime G (M1 p) = 0 :=
  ePrime_eq_zero_of_isEmpty (isEmpty_regSub_M1 p hp hC hM)

/-- `e(G, M₁) = 0` when `G` is neither `C_p³` nor `M₁`. -/
theorem hgsCount_eq_zero_M1 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    hgsCount G (M1 p) = 0 :=
  hgsCount_eq_zero_of_isEmpty (isEmpty_regSub_M1 p hp hC hM)

/-- `ẽ(G, M₁) = 0` when `G` is neither `C_p³` nor `M₁`. -/
theorem eTilde_eq_zero_M1 (hp : 3 < p) {G : Type*} [Group G] [Finite G]
    (hC : ¬ Nonempty (G ≃* CpCubed p)) (hM : ¬ Nonempty (G ≃* M1 p)) :
    eTilde G (M1 p) = 0 :=
  eTilde_eq_zero_of_isEmpty (isEmpty_regSub_M1 p hp hC hM)

end SkewBraces.OrderP3
