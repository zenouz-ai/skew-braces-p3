import SkewBraces.CompleteHeis
import SkewBraces.TypesHeis
import SkewBraces.ConjHeis

set_option linter.style.header false

/-!
# Fixed lines of the regular subgroups of `Hol(C_p³)`

Section 6 of the paper: every regular subgroup fixes a line, is conjugate to one in
family I, and the number of regular subgroups of each type that fix a given line.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- `H` contains the translations by `L` and fixes `L` pointwise (Section 5). -/
def FixesLine (L : Subgroup (CpCubed p)) (H : Subgroup (Hol (CpCubed p))) : Prop :=
  ∀ l ∈ L, SemidirectProduct.inl l ∈ H ∧ ∀ h ∈ H, h.right l = l

/-- The line `Z = ⟨ρ⟩`. -/
def lineZ : Subgroup (CpCubed p) := Subgroup.zpowers (pt p 1 0 0)

/-- `H` fixes the line `⟨u⟩` when it contains the translation by `u` and fixes `u`. -/
theorem fixes_zpowers (u : CpCubed p) (H : Subgroup (Hol (CpCubed p))) :
    FixesLine p (Subgroup.zpowers u) H ↔
      SemidirectProduct.inl u ∈ H ∧ ∀ h ∈ H, h.right u = u := by
  refine ⟨fun h => h u (Subgroup.mem_zpowers u), fun h l hl => ?_⟩
  obtain ⟨i, rfl⟩ := hl
  exact ⟨by rw [map_zpow]; exact H.zpow_mem h.1 i,
    fun g hg => by rw [map_zpow, h.2 g hg]⟩

/-- Conjugation carries a fixed line to the image line. -/
theorem fixesLine_map (α : MulAut (CpCubed p)) {L : Subgroup (CpCubed p)}
    {H : Subgroup (Hol (CpCubed p))} (h : FixesLine p L H) :
    FixesLine p (L.map α.toMonoidHom) (H.map (autConjHom α)) := by
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨⟨_, (h l hl).1, ?_⟩, ?_⟩
  · rw [autConjHom_apply]
    exact SemidirectProduct.ext rfl (by simp)
  · rintro _ ⟨g, hg, rfl⟩
    simpa [autConjHom_apply, MulAut.mul_apply] using congrArg α ((h l hl).2 g hg)

/-- Conjugation by `α⁻¹` undoes conjugation by `α`. -/
theorem map_aut_inv (α : MulAut (CpCubed p)) (H : Subgroup (Hol (CpCubed p))) :
    (H.map (autConjHom α)).map (autConjHom α⁻¹) = H := by
  rw [Subgroup.map_map, ← autConjHom_mul, inv_mul_cancel, autConjHom_one, Subgroup.map_id]

/-- The map of lines given by `α⁻¹` undoes the one given by `α`. -/
theorem map_line_inv (α : MulAut (CpCubed p)) (L : Subgroup (CpCubed p)) :
    (L.map α.toMonoidHom).map (α⁻¹).toMonoidHom = L := by
  rw [Subgroup.map_map]
  rw [show (α⁻¹).toMonoidHom.comp α.toMonoidHom = MonoidHom.id _ from
    MonoidHom.ext fun u => α.symm_apply_apply u, Subgroup.map_id]

/-- `α` sends the fixed lines of `H` to the fixed lines of its conjugate. -/
theorem fixes_map_iff (α : MulAut (CpCubed p)) (L : Subgroup (CpCubed p))
    (H : Subgroup (Hol (CpCubed p))) :
    FixesLine p (L.map α.toMonoidHom) (H.map (autConjHom α)) ↔ FixesLine p L H :=
  ⟨fun h => by simpa only [map_aut_inv, map_line_inv] using fixesLine_map p α⁻¹ h,
    fixesLine_map p α⟩

/-- Powers of a point multiply its coordinates. -/
theorem point_pow (z x y : ZMod p) (n : ℕ) :
    pt p z x y ^ n = pt p (n * z) (n * x) (n * y) := by
  change (ofAdd z, ofAdd y, ofAdd x) ^ n = (ofAdd _, ofAdd _, ofAdd _)
  simp [← ofAdd_nsmul, nsmul_eq_mul]

/-- Every nonidentity point generates a line. -/
theorem card_zpowers_point {u : CpCubed p} (hu : u ≠ 1) :
    Nat.card (Subgroup.zpowers u) = p := by
  rw [Nat.card_zpowers, orderOf_eq_prime_iff]
  refine ⟨?_, hu⟩
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  rw [point_pow, ZMod.natCast_self]
  simp only [zero_mul]
  rfl

private theorem rho_ne_one : pt p 1 0 0 ≠ 1 := by
  intro h
  exact one_ne_zero ((pt_inj p).mp h).1

theorem card_lineZ : Nat.card (lineZ p) = p :=
  card_zpowers_point p (rho_ne_one p)

private theorem line_generator {L : Subgroup (CpCubed p)} (hL : Nat.card L = p) :
    ∃ u : CpCubed p, u ≠ 1 ∧ Subgroup.zpowers u = L := by
  have : Nontrivial L := by
    by_contra hn
    have : Subsingleton L := not_nontrivial_iff_subsingleton.mp hn
    exact (Fact.out : p.Prime).ne_one (hL.symm.trans Nat.card_unique)
  obtain ⟨u, hu⟩ := exists_ne (1 : L)
  have hu' : (u : CpCubed p) ≠ 1 := fun h => hu (Subtype.ext h)
  exact ⟨u, hu', Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.prop)
    (by rw [card_zpowers_point p hu', hL])⟩

/-- Family I fixes the line `Z`. -/
theorem fixesLine_lineZ_famOne (hp : 2 < p) (q : Cp2xCpParam p) :
    FixesLine p (lineZ p) (famOne p hp q) := by
  rw [lineZ, fixes_zpowers]
  constructor
  · exact (mem_famOne p hp q 1 0 0 1).mpr (by simp [lamOne, triAut_zero])
  · rintro ⟨u, α⟩ hu
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
    obtain rfl := (mem_famOne p hp q z x y α).mp hu
    simp [triAut_apply]

/-- Family II does not fix `Z`. -/
theorem famTwo_not_fixesZ (hp : 2 < p) (k : (ZMod p)ˣ) (r q w : ZMod p) :
    ¬ FixesLine p (lineZ p) (famTwo p hp k r q w) := by
  intro h
  have hmem := ((fixes_zpowers p _ _).mp h).1
  change (⟨pt p 1 0 0, 1⟩ : Hol (CpCubed p)) ∈ famTwo p hp k r q w at hmem
  have he := (mem_famTwo p hp k r q w 1 0 0 1).mp hmem
  have hB := ((triAut_inj p).mp ((triAut_zero p).trans he)).2.1
  simp only [lamTwo, mul_zero, zero_mul, zero_div, sub_zero, one_div] at hB
  exact inv_ne_zero (Units.ne_zero k) hB.symm

private theorem unitriangular_famOne (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hZ : FixesLine p (lineZ p) H)
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C) :
    ∃ q, H = famOne p hp q := by
  rcases exists_fam_of_isRegular p hp hH hP with h | ⟨k, r, q, w, rfl⟩
  · exact h
  · exact (famTwo_not_fixesZ p hp k r q w hZ).elim

/-- Step 10: every regular subgroup fixes a line. -/
theorem exists_fixesLine {H : Subgroup (Hol (CpCubed p))} (hp : 2 < p)
    (hH : IsRegular H) :
    ∃ L : Subgroup (CpCubed p), Nat.card L = p ∧ FixesLine p L H := by
  obtain ⟨K, hK, ⟨α, rfl⟩, hP⟩ := exists_autConj_right_eq_uniMat p hH
  change IsRegular (H.map (autConjHom α)) at hK
  suffices ∃ L : Subgroup (CpCubed p), Nat.card L = p ∧
      FixesLine p L (H.map (autConjHom α)) by
    obtain ⟨L, hL, hfix⟩ := this
    refine ⟨L.map (α⁻¹).toMonoidHom, ?_, ?_⟩
    · rw [← Nat.card_congr (L.equivMapOfInjective _ (α⁻¹).injective).toEquiv, hL]
    · simpa only [map_aut_inv] using fixesLine_map p α⁻¹ hfix
  rcases exists_fam_of_isRegular p hp hK (fun h hh => by
    obtain ⟨a, b, c, he⟩ := hP h hh
    exact ⟨b, c, a, he⟩) with ⟨q, h⟩ | ⟨k, r, q, w, h⟩
  · exact ⟨lineZ p, card_lineZ p, h ▸ fixesLine_lineZ_famOne p hp q⟩
  · let u := pt p r 0 1
    refine ⟨Subgroup.zpowers u, card_zpowers_point p (fun hu => one_ne_zero
      ((pt_inj p).mp hu).2.2), ?_⟩
    rw [h, fixes_zpowers]
    constructor
    · exact (mem_famTwo p hp k r q w r 0 1 1).mpr (by simp [lamTwo, triAut_zero])
    · rintro ⟨v, β⟩ hv
      obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p v
      obtain rfl := (mem_famTwo p hp k r q w z x y β).mp hv
      simp [u, triAut_apply]

/-- Lemma `lem:line`(i): a non-abelian regular subgroup fixes exactly one line. -/
theorem existsUnique_fixesLine_of_not_comm (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hnc : ¬ ∀ a b : H, a * b = b * a) :
    ∃! L : {L : Subgroup (CpCubed p) // Nat.card L = p}, FixesLine p L.val H := by
  obtain ⟨L, hL, hfix⟩ := exists_fixesLine p hp hH
  have hcardH : Nat.card H = p ^ 3 := (card_eq_of_isRegular hH).trans (card_CpCubed p)
  have hcen := card_center_eq_prime p hcardH hnc
  have eq_cen (M : Subgroup (CpCubed p)) (hM : Nat.card M = p) (hMfix : FixesLine p M H) :
      M.map SemidirectProduct.inl = (Subgroup.center H).map H.subtype := by
    refine Subgroup.eq_of_le_of_card_ge (fun _ ⟨m, hm, hx⟩ => ?_) ?_
    · refine ⟨⟨SemidirectProduct.inl m, (hMfix m hm).1⟩,
        Subgroup.mem_center_iff.mpr fun ⟨g, hg⟩ => Subtype.ext <|
          SemidirectProduct.ext (by simp [(hMfix m hm).2 g hg, mul_comm]) (by simp), hx⟩
    · rw [← Nat.card_congr (M.equivMapOfInjective _ SemidirectProduct.inl_injective).toEquiv,
        ← Nat.card_congr ((Subgroup.center H).equivMapOfInjective _ H.subtype_injective).toEquiv,
        hM, hcen]
  exact ⟨⟨L, hL⟩, hfix, fun ⟨K, hK⟩ hKfix => Subtype.ext <|
    Subgroup.map_injective SemidirectProduct.inl_injective
      ((eq_cen K hK hKfix).trans (eq_cen L hL hfix).symm)⟩

/-- The equations for the points of the fixed lines of a member of family I. -/
theorem fixed_point_famOne (hp : 2 < p) (q : Cp2xCpParam p) (z x y : ZMod p) :
    (SemidirectProduct.inl (pt p z x y) ∈ famOne p hp q ∧
      ∀ h ∈ famOne p hp q, h.right (pt p z x y) = pt p z x y) ↔
      q.val.2.1 * x = 0 ∧
      q.val.1 * x + q.val.2.2.2.1 * y = 0 ∧
      q.val.2.2.1 * x + q.val.2.2.2.2 * y = 0 ∧
      (q.val.2.2.1 - q.val.2.2.2.1) * x = 0 ∧
      (q.val.2.2.1 - q.val.2.2.2.1) * y = 0 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  let q : Cp2xCpParam p := ⟨(a, b, c, s, t), hbt⟩
  change (_ ∈ famOne p hp q ∧ ∀ h ∈ famOne p hp q, _) ↔
    b * x = 0 ∧ a * x + s * y = 0 ∧ c * x + t * y = 0 ∧
      (c - s) * x = 0 ∧ (c - s) * y = 0
  have binom (u v : ZMod p) (hu : b * u = 0 ∨ b * v = 0) :
      (b * (c - s) * (u * (u - 1) / 2)) * v = 0 := by
    have he : b * u * v = 0 := by
      rcases hu with hu | hv
      · rw [hu, zero_mul]
      · rw [mul_assoc, mul_comm u, ← mul_assoc, hv, zero_mul]
    simp only [div_eq_mul_inv]
    linear_combination (c - s) * (u - 1) * (2 : ZMod p)⁻¹ * he
  have trans_mem : SemidirectProduct.inl (pt p z x y) ∈ famOne p hp q ↔
      b * x = 0 ∧ a * x + s * y = 0 ∧ c * x + t * y = 0 := by
    change (⟨pt p z x y, 1⟩ : Hol (CpCubed p)) ∈ famOne p hp q ↔ _
    rw [mem_famOne, ← triAut_zero p, triAut_inj]
    simp only [lamOne, q, eq_comm (a := (0 : ZMod p))]
    constructor
    · rintro ⟨hA, hB, hC⟩
      have he := binom x 1 (Or.inl hB)
      simp only [mul_one] at he
      exact ⟨hB, by simpa [he] using hA, hC⟩
    · rintro ⟨hB, hA, hC⟩
      have he := binom x 1 (Or.inl hB)
      simp only [mul_one] at he
      exact ⟨by simp [hA, he], hB, hC⟩
  rw [trans_mem]
  constructor
  · rintro ⟨⟨hB, hA, hC⟩, hfix⟩
    have entry (u v : ZMod p) :=
      hfix ⟨pt p 0 u v, _⟩ ((mem_famOne p hp q 0 u v _).mpr rfl)
    have hσ := entry 1 0
    have hτ := entry 0 1
    simp only [q, lamOne, triAut_apply, pt_inj, mul_one, mul_zero, zero_mul, sub_self,
      zero_div, add_zero, zero_add, add_assoc, eq_self, true_and,
      and_true] at hσ hτ
    exact ⟨hB, hA, hC, by linear_combination hC - hτ, by linear_combination hσ.1 - hA⟩
  · rintro ⟨hB, hA, hC, hcx, hcy⟩
    refine ⟨⟨hB, hA, hC⟩, ?_⟩
    rintro ⟨u, α⟩ hu
    obtain ⟨z', x', y', rfl⟩ := exists_eq_pt p u
    obtain rfl := (mem_famOne p hp q z' x' y' α).mp hu
    simp only [q, lamOne, triAut_apply, pt_inj, true_and]
    refine ⟨?_, ?_⟩
    · linear_combination x' * (hA + hcy) + y' * (hC - hcx) +
        binom x' x (Or.inr hB)
    · linear_combination x' * hB

/-- Step 11: `Z` is the only fixed line if `c ≠ s` or `at - cs ≠ 0`. -/
theorem eq_lineZ_of_fixesLine (hp : 2 < p) (q : Cp2xCpParam p)
    (hq : q.val.2.2.1 ≠ q.val.2.2.2.1 ∨
      q.val.1 * q.val.2.2.2.2 - q.val.2.2.1 * q.val.2.2.2.1 ≠ 0)
    {L : Subgroup (CpCubed p)} (hL : Nat.card L = p) (h : FixesLine p L (famOne p hp q)) :
    L = lineZ p := by
  obtain ⟨u, hu, rfl⟩ := line_generator p hL
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  obtain ⟨-, hA, hC, hcx, hcy⟩ := (fixed_point_famOne p hp q z x y).mp
    ((fixes_zpowers p _ _).mp h)
  have hxy : x = 0 ∧ y = 0 := by
    rcases hq with h | h
    · exact ⟨(mul_eq_zero.mp hcx).resolve_left (sub_ne_zero.mpr h),
        (mul_eq_zero.mp hcy).resolve_left (sub_ne_zero.mpr h)⟩
    · refine ⟨(mul_eq_zero.mp ?_).resolve_left h, (mul_eq_zero.mp ?_).resolve_left h⟩
      · linear_combination q.val.2.2.2.2 * hA - q.val.2.2.2.1 * hC
      · linear_combination q.val.1 * hC - q.val.2.2.1 * hA
  obtain ⟨rfl, rfl⟩ := hxy
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ?_) ?_
  · refine ⟨(z.val : ℤ), ?_⟩
    change pt p 1 0 0 ^ (z.val : ℤ) = _
    rw [zpow_natCast, point_pow, ZMod.natCast_zmod_val, mul_one, mul_zero]
  · rw [card_lineZ p, card_zpowers_point p hu]

private abbrev F := ZMod p

private theorem matrix_apply (g : GL (Fin 3) (F p)) (z x y : F p) :
    autCpCubed p g (pt p z x y) =
      pt p (g.val 0 0 * z + g.val 0 1 * y + g.val 0 2 * x)
        (g.val 2 0 * z + g.val 2 1 * y + g.val 2 2 * x)
        (g.val 1 0 * z + g.val 1 1 * y + g.val 1 2 * x) := by
  rw [pt, autCpCubed_apply, pt]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem line_to_Z {L : Subgroup (CpCubed p)} (hL : Nat.card L = p) :
    ∃ α : MulAut (CpCubed p), L.map α.toMonoidHom = lineZ p := by
  obtain ⟨u, hu, rfl⟩ := line_generator p hL
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  suffices ∃ g : GL (Fin 3) (F p), autCpCubed p g (pt p 1 0 0) = pt p z x y by
    obtain ⟨g, hg⟩ := this
    exact ⟨(autCpCubed p g).symm, by
      rw [MonoidHom.map_zpowers, ← hg]; simp [lineZ]⟩
  by_cases hz : z = 0
  · by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx => hu (by subst_vars; rfl)
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![z, 0, 1; y, 1, 0; x, 0, 0]
        (by simpa [Matrix.det_fin_three] using hx), by simp [matrix_apply]⟩
    · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![z, 1, 0; y, 0, 0; x, 0, 1]
        (by simpa [Matrix.det_fin_three] using hy), by simp [matrix_apply]⟩
  · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![z, 0, 0; y, 1, 0; x, 0, 1]
      (by simpa [Matrix.det_fin_three] using hz), by simp [matrix_apply]⟩

private def flagMat : Option (F p) → GL (Fin 3) (F p)
  | none => 1
  | some j => Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0, 0; 0, j, 1; 0, 1, 0]
      (by simp [Matrix.det_fin_three])

private abbrev flagAut (i : Option (F p)) := autCpCubed p (flagMat p i)

@[simp] private theorem flag_none : flagAut p none = 1 := map_one (autCpCubed p)

private theorem flag_some (j z x y : F p) :
    flagAut p (some j) (pt p z x y) = pt p z y (x + j * y) := by
  simp [matrix_apply, flagMat, add_comm]

private theorem flag_symm_some (j z x y : F p) :
    (flagAut p (some j)).symm (pt p z x y) = pt p z (y - j * x) x := by
  apply (flagAut p (some j)).injective
  simp [flag_some]

private theorem flag_line (i : Option (F p)) :
    (lineZ p).map (flagAut p i).toMonoidHom = lineZ p := by
  cases i <;> simp [lineZ, MonoidHom.map_zpowers, flag_some]

private abbrev xy (u : CpCubed p) : F p × F p := (u.2.2.toAdd, u.2.1.toAdd)

omit [Fact p.Prime] in
@[simp] private theorem xy_pt (z x y : F p) : xy p (pt p z x y) = (x, y) := rfl

/-- An automorphism that fixes `ρ` acts linearly on `V/Z`. -/
private theorem exists_xy_linear (α : MulAut (CpCubed p)) (h : α (pt p 1 0 0) = pt p 1 0 0) :
    ∃ φ : F p × F p →ₗ[F p] F p × F p, ∀ u, xy p (α u) = φ (xy p u) := by
  obtain ⟨g, rfl⟩ := (autCpCubed p).surjective α
  simp only [matrix_apply, pt_inj, mul_one, mul_zero, add_zero] at h
  refine ⟨{ toFun := fun v => (g.val 2 1 * v.2 + g.val 2 2 * v.1, g.val 1 1 * v.2 + g.val 1 2 * v.1)
            map_add' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring)
            map_smul' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring) }, fun u => ?_⟩
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  simp [matrix_apply, h.2.1, h.2.2]

private theorem flag_fixes_rho (i : Option (F p)) :
    flagAut p i (pt p 1 0 0) = pt p 1 0 0 := by
  cases i <;> simp [flag_some]

/-- A flag automorphism acts on the coordinates of `V/Z`. -/
private theorem xy_flagAut (i : Option (F p)) (u : CpCubed p) :
    xy p (flagAut p i u) =
      match i with
      | none => xy p u
      | some j => ((xy p u).2, (xy p u).1 + j * (xy p u).2) := by
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  cases i with
  | none => rw [flag_none, MulAut.one_apply]
  | some j => rw [flag_some, xy_pt, xy_pt]

private theorem exists_xy_fixed {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hZ : FixesLine p (lineZ p) H) :
    ∃ v : F p × F p, v ≠ 0 ∧ ∀ h ∈ H, xy p (h.right (pt p 0 v.1 v.2)) = v := by
  have hr (h : H) := ((fixes_zpowers p _ _).mp hZ).2 h.val h.prop
  let act (h : H) (v : F p × F p) := xy p (h.val.right (pt p 0 v.1 v.2))
  let : MulAction H (F p × F p) :=
    { smul := act
      one_smul := fun _ => rfl
      mul_smul := fun g h v => by
        change xy p (g.val.right (h.val.right (pt p 0 v.1 v.2))) = act g (act h v)
        obtain ⟨φ, hφ⟩ := exists_xy_linear p _ (hr g)
        simp only [act, hφ, xy_pt] }
  have hpg : IsPGroup p H := IsPGroup.iff_card.mpr
    ⟨3, (card_eq_of_isRegular hH).trans (card_CpCubed p)⟩
  -- The quotient has cardinal divisible by p, and its zero vector is fixed.
  have hmod := hpg.card_modEq_card_fixedPoints (F p × F p)
  have hzero : (0 : F p × F p) ∈ MulAction.fixedPoints H (F p × F p) :=
    fun h => show xy p (h.val.right 1) = 0 by rw [map_one]; rfl
  by_contra! hn
  have : Unique (MulAction.fixedPoints H (F p × F p)) :=
    ⟨⟨⟨0, hzero⟩⟩, fun v => Subtype.ext (by
      by_contra hv
      obtain ⟨h, hh, hne⟩ := hn v.val hv
      exact hne (v.prop ⟨h, hh⟩))⟩
  rw [Nat.card_prod, Nat.card_zmod,
    Nat.card_unique (α := MulAction.fixedPoints H (F p × F p))] at hmod
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp <|
    hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p p))))

/-- Some flag automorphism sends `τ` to a point whose class in `V/Z` is fixed by `H`. -/
private theorem exists_flag_fixed {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hZ : FixesLine p (lineZ p) H) :
    ∃ i, ∀ h ∈ H, xy p (h.right (flagAut p i (pt p 0 0 1))) = xy p (flagAut p i (pt p 0 0 1)) := by
  obtain ⟨v, hv, hf⟩ := exists_xy_fixed p hH hZ
  -- Every point whose class is a multiple of the fixed class `v` will do.
  have key {u : CpCubed p} {c : F p} (hu : xy p u = c • v) (h) (hh : h ∈ H) :
      xy p (h.right u) = xy p u := by
    obtain ⟨φ, hφ⟩ := exists_xy_linear p h.right (((fixes_zpowers p _ _).mp hZ).2 h hh)
    have hφv : φ v = v := (hφ (pt p 0 v.1 v.2)).symm.trans (hf h hh)
    rw [hφ, hu, map_smul, hφv]
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun hy => hv (Prod.ext hx hy)
    exact ⟨none, key (c := v.2⁻¹) (by rw [xy_flagAut, xy_pt]; ext <;> simp [hx, hy])⟩
  · exact ⟨some (v.2 / v.1), key (c := v.1⁻¹) (by
      rw [xy_flagAut, xy_pt]; ext <;> simp [hx, div_eq_inv_mul])⟩

/-- The automorphism parts of a regular subgroup have determinant `1`. -/
theorem det_right_one {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (h : H) :
    Matrix.GeneralLinearGroup.det ((autCpCubed p).symm h.val.right) = 1 := by
  let f : H →* (F p)ˣ := Matrix.GeneralLinearGroup.det.comp
    ((autCpCubed p).symm.toMonoidHom.comp (SemidirectProduct.rightHom.comp H.subtype))
  have hpg : IsPGroup p H := IsPGroup.iff_card.mpr
    ⟨3, (card_eq_of_isRegular hH).trans (card_CpCubed p)⟩
  obtain ⟨k, hk⟩ := hpg h
  -- `x ^ p = x` in `ZMod p`, so the only element of `p`-power order in `(ZMod p)ˣ` is `1`.
  have h1 : f h ^ p ^ k = 1 := by rw [← map_pow, hk, map_one]
  have h2 := congrArg Units.val h1
  rw [Units.val_pow_eq_pow_val, ZMod.pow_card_pow] at h2
  exact Units.ext h2

private theorem tri_of_fixed_flag {H : Subgroup (Hol (CpCubed p))} (hH : IsRegular H)
    (hZ : FixesLine p (lineZ p) H) (hτ : ∀ h ∈ H, xy p (h.right (pt p 0 0 1)) = (0, 1)) :
    ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C := by
  intro h hh
  let g := (autCpCubed p).symm h.right
  have he : autCpCubed p g = h.right := (autCpCubed p).apply_symm_apply _
  have hr := ((fixes_zpowers p _ _).mp hZ).2 h hh
  rw [← he] at hr
  have ht := hτ h hh
  rw [← he, matrix_apply] at ht
  simp only [xy_pt, mul_zero, mul_one, zero_add, add_zero, Prod.mk.injEq] at ht
  simp [matrix_apply, pt_inj] at hr
  have hd := congrArg (fun u : (F p)ˣ => (u : F p)) (det_right_one p hH ⟨h, hh⟩)
  change g.val.det = 1 at hd
  simp [Matrix.det_fin_three, hr.1, hr.2.1, hr.2.2, ht.1, ht.2] at hd
  refine ⟨g.val 0 2, g.val 1 2, g.val 0 1, ?_⟩
  rw [← he]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uniMat, hr.1, hr.2.1, hr.2.2, ht.1, ht.2, hd]

private theorem flag_famOne (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hZ : FixesLine p (lineZ p) H) :
    ∃ i q, H = (famOne p hp q).map (autConjHom (flagAut p i)) := by
  obtain ⟨i, hf⟩ := exists_flag_fixed p hH hZ
  let α := flagAut p i
  have hswap : (lineZ p).map (α⁻¹).toMonoidHom = lineZ p := by
    have h := map_line_inv p α (lineZ p)
    rwa [flag_line] at h
  have hZ' := fixesLine_map p α⁻¹ hZ
  rw [hswap] at hZ'
  have ht : ∀ h ∈ H.map (autConjHom α⁻¹), xy p (h.right (pt p 0 0 1)) = (0, 1) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [autConjHom_apply]
    change xy p (α.symm (h.right (α (pt p 0 0 1)))) = _
    have hρinv : α.symm (pt p 1 0 0) = pt p 1 0 0 := by
      apply α.injective
      rw [MulEquiv.apply_symm_apply, flag_fixes_rho]
    obtain ⟨φ, hφ⟩ := exists_xy_linear p α.symm hρinv
    rw [hφ, hf h hh, ← hφ, MulEquiv.symm_apply_apply, xy_pt]
  have hH' := isRegular_map_autConjHom α⁻¹ hH
  obtain ⟨q, hq⟩ := unitriangular_famOne p hp hH' hZ' (tri_of_fixed_flag p hH' hZ' ht)
  refine ⟨i, q, ?_⟩
  change H = (famOne p hp q).map (autConjHom α)
  rw [← hq, Subgroup.map_map, ← autConjHom_mul, mul_inv_cancel, autConjHom_one, Subgroup.map_id]

/-- Steps 10 and 12: every regular subgroup is conjugate to one in family I. -/
theorem exists_autConj_famOne (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) : ∃ q, AutConj (CpCubed p) H (famOne p hp q) := by
  obtain ⟨L, hL, hfix⟩ := exists_fixesLine p hp hH
  obtain ⟨α, hα⟩ := line_to_Z p hL
  have hZ := fixesLine_map p α hfix
  rw [hα] at hZ
  obtain ⟨i, q, hq⟩ := flag_famOne p hp (isRegular_map_autConjHom α hH) hZ
  refine ⟨q, (flagAut p i)⁻¹ * α, ?_⟩
  change famOne p hp q = H.map (autConjHom ((flagAut p i)⁻¹ * α))
  rw [autConjHom_mul, ← Subgroup.map_map, hq, map_aut_inv]

private noncomputable abbrev flagSub (hp : 2 < p) (i : Option (F p)) (q : Cp2xCpParam p) :=
  (famOne p hp q).map (autConjHom (flagAut p i))

@[simp] private theorem flagSub_none (hp : 2 < p) (q : Cp2xCpParam p) :
    flagSub p hp none q = famOne p hp q := by
  simp only [flagSub, flag_none, autConjHom_one, Subgroup.map_id]

private def xyFixed (H : Subgroup (Hol (CpCubed p))) (x y : F p) : Prop :=
  ∀ h ∈ H, xy p (h.right (pt p 0 x y)) = (x, y)

private theorem xyFixed_famOne (hp : 2 < p) (q : Cp2xCpParam p) (x y : F p) :
    xyFixed p (famOne p hp q) x y ↔ q.val.2.1 * x = 0 := by
  constructor
  · intro h
    have he := h ⟨pt p 0 1 0, _⟩ ((mem_famOne p hp q 0 1 0 _).mpr rfl)
    simpa [lamOne, triAut_apply] using he
  · intro h
    rintro ⟨u, α⟩ hu
    obtain ⟨z, x', y', rfl⟩ := exists_eq_pt p u
    obtain rfl := (mem_famOne p hp q z x' y' α).mp hu
    simp [lamOne, triAut_apply, show q.val.2.1 * x' * x = 0 by linear_combination x' * h]

private theorem xyFixed_flag (hp : 2 < p) (j x y : F p) (q : Cp2xCpParam p) :
    xyFixed p (flagSub p hp (some j) q) x y ↔ q.val.2.1 * (y - j * x) = 0 := by
  rw [← xyFixed_famOne p hp q (y - j * x) x]
  have step (h : Hol (CpCubed p)) :
      xy p ((autConjHom (flagAut p (some j)) h).right (pt p 0 x y)) = (x, y) ↔
        xy p (h.right (pt p 0 (y - j * x) x)) = (y - j * x, x) := by
    rw [autConjHom_apply]
    change xy p (flagAut p (some j) (h.right ((flagAut p (some j)).symm _))) = _ ↔ _
    rw [flag_symm_some, xy_flagAut]
    constructor
    · intro he
      obtain ⟨hx, hy⟩ := Prod.mk.inj he
      refine Prod.ext ?_ hx
      linear_combination hy - j * hx
    · intro he
      obtain ⟨hx, hy⟩ := Prod.mk.inj he
      simp [hx, hy]
  constructor
  · exact fun h g hg => (step g).mp (h _ (Subgroup.mem_map_of_mem _ hg))
  · intro h g hg
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
    exact (step g').mpr (h g' hg')

/-- If `b = 0`, a flag conjugate of family I acts trivially on `V/Z`. -/
private theorem xyFixed_flagSub_of_b_zero (hp : 2 < p) (i : Option (F p))
    (q : Cp2xCpParam p) (hb : q.val.2.1 = 0) (x y : F p) :
    xyFixed p (flagSub p hp i q) x y := by
  cases i with
  | none => rw [flagSub_none, xyFixed_famOne, hb, zero_mul]
  | some j => rw [xyFixed_flag, hb, zero_mul]

private theorem flagSub_eq (hp : 2 < p) {i j : Option (F p)} {q q' : Cp2xCpParam p}
    (hi : i = none ∨ q.val.2.1 ≠ 0) (hj : j = none ∨ q'.val.2.1 ≠ 0)
    (he : flagSub p hp i q = flagSub p hp j q') : i = j ∧ q = q' := by
  have hf (x y : F p) : xyFixed p (flagSub p hp i q) x y ↔
      xyFixed p (flagSub p hp j q') x y := he ▸ Iff.rfl
  have hij : i = j := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some k =>
        exact ((hj.resolve_left (by simp)) (by
          simpa [xyFixed_famOne, xyFixed_flag] using (hf 0 1).mp)).elim
    | some k =>
      cases j with
      | none =>
        exact ((hi.resolve_left (by simp)) (by
          simpa [xyFixed_famOne, xyFixed_flag] using (hf 0 1).mpr)).elim
      | some k' =>
        have h : q'.val.2.1 * (k - k') = 0 := by
          simpa [xyFixed_flag] using (hf 1 k).mp
        exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
          (hj.resolve_left (by simp))))
  subst j
  exact ⟨rfl, famOne_injective p hp (Subgroup.map_injective (autConjHom_injective _) he)⟩

/-- Regular subgroups with the property `P`. -/
abbrev Reg (P : Subgroup (Hol (CpCubed p)) → Prop) :=
  {H // IsRegular H ∧ P H}

/-- Regular subgroups with the property `P` that fix the line `L`. -/
abbrev AtLine (P : Subgroup (Hol (CpCubed p)) → Prop) (L : Subgroup (CpCubed p)) :=
  {H : Reg p P // FixesLine p L H.val}

/-- `P` does not change under conjugation by `Aut N`. -/
def ConjInvariant (P : Subgroup (Hol (CpCubed p)) → Prop) : Prop :=
  ∀ α H, P (H.map (autConjHom α)) ↔ P H

/-- The isomorphism type does not change under conjugation. -/
theorem iso_invariant {G : Type*} [Group G] :
    ConjInvariant p (fun H => Nonempty (H ≃* G)) := by
  intro α H
  let e := H.equivMapOfInjective _ (autConjHom_injective α)
  exact ⟨Nonempty.map e.trans, Nonempty.map e.symm.trans⟩

private noncomputable def regMap (P : Subgroup (Hol (CpCubed p)) → Prop)
    (hP : ConjInvariant p P) (α : MulAut (CpCubed p)) : Reg p P ≃ Reg p P := by
  let f (β : MulAut (CpCubed p)) (H : Reg p P) : Reg p P :=
    ⟨H.val.map (autConjHom β), isRegular_map_autConjHom β H.prop.1,
      (hP β H.val).mpr H.prop.2⟩
  exact ⟨f α, f α⁻¹, fun H => Subtype.ext (map_aut_inv p α H.val),
    fun H => Subtype.ext (by simpa only [inv_inv] using map_aut_inv p α⁻¹ H.val)⟩

/-- Every line is fixed by the same number of regular subgroups with the property `P`. -/
theorem card_at_line (P : Subgroup (Hol (CpCubed p)) → Prop)
    (hP : ConjInvariant p P) {L : Subgroup (CpCubed p)} (hL : Nat.card L = p) :
    Nat.card (AtLine p P L) = Nat.card (AtLine p P (lineZ p)) := by
  obtain ⟨α, hα⟩ := line_to_Z p hL
  refine Nat.card_congr (Equiv.subtypeEquiv (regMap p P hP α) fun H => ?_)
  change FixesLine p L H.val ↔ FixesLine p (lineZ p) (H.val.map (autConjHom α))
  rw [← hα, fixes_map_iff]

/-- The regular subgroups with the property `P` that fix `Z`, counted by the parameters of family I:
those with `b = 0` count once, and those with `b ≠ 0` once for each of the `p + 1` flags. -/
theorem card_at_Z (hp : 2 < p) (P : Subgroup (Hol (CpCubed p)) → Prop)
    (hP : ConjInvariant p P) (Q : Cp2xCpParam p → Prop)
    (hQ : ∀ q, P (famOne p hp q) ↔ Q q) :
    Nat.card (AtLine p P (lineZ p)) =
      Nat.card {q // q.val.2.1 = 0 ∧ Q q} + (p + 1) * Nat.card {q // q.val.2.1 ≠ 0 ∧ Q q} := by
  let make (i : Option (F p)) (q : Cp2xCpParam p) (hq : Q q) : AtLine p P (lineZ p) :=
    ⟨⟨flagSub p hp i q, isRegular_map_autConjHom _ (famOne_isRegular p hp q),
      (hP _ _).mpr ((hQ q).mpr hq)⟩,
      flag_line p i ▸ fixesLine_map p _ (fixesLine_lineZ_famOne p hp q)⟩
  let f : {q // q.val.2.1 = 0 ∧ Q q} ⊕ Option (F p) × {q // q.val.2.1 ≠ 0 ∧ Q q} →
      AtLine p P (lineZ p) :=
    Sum.elim (fun q => make none q.val q.prop.2) (fun (i, q) => make i q.val q.prop.2)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have he := congrArg (fun H : AtLine p P (lineZ p) => H.val.val) hab
      rcases a with q | ⟨i, q⟩ <;> rcases b with q' | ⟨j, q'⟩
      · exact congrArg Sum.inl (Subtype.ext (flagSub_eq p hp (Or.inl rfl) (Or.inl rfl) he).2)
      · have h := (flagSub_eq p hp (Or.inl rfl) (Or.inr q'.prop.1) he).2
        exact (q'.prop.1 (h ▸ q.prop.1)).elim
      · have h := (flagSub_eq p hp (Or.inr q.prop.1) (Or.inl rfl) he).2
        exact (q.prop.1 (h.symm ▸ q'.prop.1)).elim
      · obtain ⟨rfl, h⟩ := flagSub_eq p hp (Or.inr q.prop.1) (Or.inr q'.prop.1) he
        exact congrArg (fun q => Sum.inr (i, q)) (Subtype.ext h)
    · intro ⟨⟨H, hH, hPH⟩, hZ⟩
      obtain ⟨i, q, rfl⟩ := flag_famOne p hp hH hZ
      have hq := (hQ q).mp ((hP _ _).mp hPH)
      have extH {a b : AtLine p P (lineZ p)} (h : a.val.val = b.val.val) : a = b :=
        Subtype.ext (Subtype.ext h)
      -- If `b = 0` the action on `V/Z` is trivial, so the conjugate is unitriangular.
      by_cases hb : q.val.2.1 = 0
      · have htriv : ∀ x y, xyFixed p (flagSub p hp i q) x y :=
          fun x y => xyFixed_flagSub_of_b_zero p hp i q hb x y
        obtain ⟨q', hq'⟩ := unitriangular_famOne p hp hH hZ
          (tri_of_fixed_flag p hH hZ fun h hh => htriv 0 1 h hh)
        have hb' : q'.val.2.1 = 0 := by
          simpa using (xyFixed_famOne p hp q' 1 0).mp (hq' ▸ htriv 1 0)
        exact ⟨Sum.inl ⟨q', hb', (hQ q').mp (hq' ▸ hPH)⟩, extH (by
          change flagSub p hp none q' = flagSub p hp i q
          exact (flagSub_none p hp q').trans hq'.symm)⟩
      · exact ⟨Sum.inr (i, ⟨q, hb, hq⟩), extH rfl⟩
  have : Finite (Cp2xCpParam p) := Subtype.finite
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Option (F p)), Fintype.card_option, ZMod.card]

/-- Family I has type `C_p³` exactly when `c = s`, and type `M₁` otherwise. -/
theorem famOne_iso_iff (hp : 3 < p) (q : Cp2xCpParam p) :
    (Nonempty (famOne p (Nat.lt_of_succ_lt hp) q ≃* CpCubed p) ↔
        q.val.2.2.1 = q.val.2.2.2.1) ∧
      (Nonempty (famOne p (Nat.lt_of_succ_lt hp) q ≃* M1 p) ↔
        q.val.2.2.1 ≠ q.val.2.2.2.1) := by
  refine ⟨⟨?_, famOne_iso_CpCubed p hp q⟩, ⟨?_, famOne_iso_M1 p hp q⟩⟩
  · rintro ⟨e⟩
    by_contra hq
    obtain ⟨f⟩ := famOne_iso_M1 p hp q hq
    exact (isEmpty_mulEquiv_CpCubed_M1 p).false (e.symm.trans f)
  · rintro ⟨e⟩ hq
    obtain ⟨f⟩ := famOne_iso_CpCubed p hp q hq
    exact (isEmpty_mulEquiv_CpCubed_M1 p).false (f.symm.trans e)

/-- Removing one point lowers the number of points by one. -/
theorem card_ne_point {A : Type*} [Finite A] (a : A) :
    Nat.card {b : A // b ≠ a} = Nat.card A - 1 := by
  classical
  let := Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card]
  exact Set.card_ne_eq a

private theorem card_param_diff (P : F p → Prop) :
    Nat.card {q : Cp2xCpParam p // q.val.2.1 = 0 ∧ P (q.val.2.2.2.1 - q.val.2.2.1)} =
      p ^ 3 * Nat.card {d // P d} ∧
    Nat.card {q : Cp2xCpParam p // q.val.2.1 ≠ 0 ∧ P (q.val.2.2.2.1 - q.val.2.2.1)} =
      (p - 1) * p ^ 2 * Nat.card {d // P d} := by
  let e₀ : F p × F p × F p × {d // P d} ≃
      {q : Cp2xCpParam p // q.val.2.1 = 0 ∧ P (q.val.2.2.2.1 - q.val.2.2.1)} :=
    { toFun := fun (a, c, t, d) =>
        ⟨⟨(a, 0, c, d.val + c, t), zero_mul _⟩, rfl, by simpa using d.prop⟩
      invFun := fun ⟨⟨⟨a, _, c, s, t⟩, _⟩, _, h⟩ => (a, c, t, ⟨s - c, h⟩)
      left_inv := by rintro ⟨a, c, t, d⟩; simp
      right_inv := by
        rintro ⟨⟨⟨a, b, c, s, t⟩, _⟩, hb, _⟩
        change b = 0 at hb
        subst b
        simp }
  let e₁ : {b : F p // b ≠ 0} × F p × F p × {d // P d} ≃
      {q : Cp2xCpParam p // q.val.2.1 ≠ 0 ∧ P (q.val.2.2.2.1 - q.val.2.2.1)} :=
    { toFun := fun (b, a, c, d) =>
        ⟨⟨(a, b.val, c, d.val + c, 0), mul_zero _⟩, b.prop, by simpa using d.prop⟩
      invFun := fun ⟨⟨⟨a, b, c, s, _⟩, _⟩, hb, h⟩ => (⟨b, hb⟩, a, c, ⟨s - c, h⟩)
      left_inv := by rintro ⟨b, a, c, d⟩; simp
      right_inv := by
        rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hb, _⟩
        have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
        subst t
        simp }
  constructor
  · rw [← Nat.card_congr e₀, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  · rw [← Nat.card_congr e₁, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      card_ne_point, Nat.card_zmod]
    ring

omit [Fact p.Prime] in
theorem square_sub_one : (p + 1) * (p - 1) = p ^ 2 - 1 := by
  rw [Nat.mul_sub, mul_one, show (p + 1) * p = p ^ 2 + p by ring]
  omega

/-- If the type depends only on `s - c`, the count at `Z` factors through that difference. -/
private theorem card_at_Z_pred (hp : 2 < p) (P : Subgroup (Hol (CpCubed p)) → Prop)
    (hP : ConjInvariant p P) (Pred : F p → Prop)
    (hQ : ∀ q, P (famOne p hp q) ↔ Pred (q.val.2.2.2.1 - q.val.2.2.1)) :
    Nat.card (AtLine p P (lineZ p)) =
      (p ^ 2 + p - 1) * p ^ 2 * Nat.card {d : F p // Pred d} := by
  rw [card_at_Z p hp P hP (fun q => Pred (q.val.2.2.2.1 - q.val.2.2.1)) hQ,
    (card_param_diff p Pred).1, (card_param_diff p Pred).2]
  have hsub : p ^ 2 + p - 1 = p + (p + 1) * (p - 1) := by
    rw [square_sub_one]
    have := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
    omega
  rw [hsub, show p ^ 3 = p * p ^ 2 by ring]
  ring

/-- Step 12: the two isomorphism types have the stated counts at every line. -/
theorem card_regular_fixesLine (hp : 3 < p) {L : Subgroup (CpCubed p)}
    (hL : Nat.card L = p) :
    Nat.card {H : RegSub (CpCubed p) (CpCubed p) // FixesLine p L H.val} =
      (p ^ 2 + p - 1) * p ^ 2 ∧
    Nat.card {H : RegSub (M1 p) (CpCubed p) // FixesLine p L H.val} =
      (p - 1) * (p ^ 2 + p - 1) * p ^ 2 := by
  constructor
  · let P (H : Subgroup (Hol (CpCubed p))) := Nonempty (H ≃* CpCubed p)
    change Nat.card (AtLine p P L) = _
    rw [card_at_line p P (iso_invariant p) hL,
      card_at_Z_pred p (Nat.lt_of_succ_lt hp) P (iso_invariant p) (· = 0) (fun q =>
        (famOne_iso_iff p hp q).1.trans (by simp [sub_eq_zero, eq_comm]))]
    have : Nat.card {d : F p // d = 0} = 1 := by
      have : Unique {d : F p // d = 0} := ⟨⟨⟨0, rfl⟩⟩, fun d => Subtype.ext d.prop⟩
      exact Nat.card_unique
    rw [this, mul_one]
  · let P (H : Subgroup (Hol (CpCubed p))) := Nonempty (H ≃* M1 p)
    change Nat.card (AtLine p P L) = _
    rw [card_at_line p P (iso_invariant p) hL,
      card_at_Z_pred p (Nat.lt_of_succ_lt hp) P (iso_invariant p) (· ≠ 0) (fun q =>
        (famOne_iso_iff p hp q).2.trans (by simp [sub_eq_zero, eq_comm])),
      card_ne_point, Nat.card_zmod]
    ring

end SkewBraces.OrderP3
