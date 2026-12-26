import SkewBraces.AutCpCubed
import SkewBraces.FamilyCp2xCp

set_option linter.style.header false

/-!
# The two families in Theorem S

We construct the two families of regular subgroups of the holomorph of the
elementary abelian group of order `p³` and show that their parameters are unique.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- The point `zρ + xσ + yτ` of `C_p³`. -/
def pt (z x y : ZMod p) : CpCubed p := vecCpCubed p ![z, y, x]

/-- The automorphism `(A, B, C)` of (2.1). -/
noncomputable def triAut (A B C : ZMod p) : MulAut (CpCubed p) :=
  autCpCubed p (uniMat p C A B)

/-- Multiplication of points adds their coordinates. -/
theorem pt_mul (z x y z' x' y' : ZMod p) :
    pt p z x y * pt p z' x' y' = pt p (z + z') (x + x') (y + y') := rfl

set_option linter.unusedSectionVars false in
/-- A point determines all three coordinates. -/
theorem pt_inj {z x y z' x' y' : ZMod p} :
    pt p z x y = pt p z' x' y' ↔ z = z' ∧ x = x' ∧ y = y' := by
  change (z, y, x) = (z', y', x') ↔ _
  simp [and_comm]

set_option linter.unusedSectionVars false in
/-- Every element of `C_p³` has point coordinates. -/
theorem exists_eq_pt (u : CpCubed p) : ∃ z x y, u = pt p z x y := by
  obtain ⟨z, y, x⟩ := u
  exact ⟨toAdd z, toAdd x, toAdd y, rfl⟩

/-- The unitriangular action of (2.1) in point coordinates. -/
theorem triAut_apply (A B C z x y : ZMod p) :
    triAut p A B C (pt p z x y) = pt p (z + A * x + C * y) x (y + B * x) := by
  rw [triAut, pt, autCpCubed_apply, pt]
  apply congrArg (vecCpCubed p)
  funext i
  fin_cases i <;> simp [uniMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Composition of the unitriangular automorphisms follows (2.2). -/
theorem triAut_mul (A B C A' B' C' : ZMod p) :
    triAut p A B C * triAut p A' B' C' = triAut p (A + A' + C * B') (B + B') (C + C') := by
  apply MulEquiv.ext
  intro u
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  rw [MulAut.mul_apply, triAut_apply, triAut_apply, triAut_apply, pt_inj]
  exact ⟨by ring, rfl, by ring⟩

/-- The zero triple gives the identity automorphism. -/
theorem triAut_zero : triAut p 0 0 0 = 1 := by
  apply MulEquiv.ext
  intro u
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  simp [triAut_apply]

/-- A unitriangular automorphism determines all three entries. -/
theorem triAut_inj {A B C A' B' C' : ZMod p} :
    triAut p A B C = triAut p A' B' C' ↔ A = A' ∧ B = B' ∧ C = C' := by
  constructor
  · intro h
    have hσ := congrArg (fun α : MulAut (CpCubed p) => α (pt p 0 1 0)) h
    have hτ := congrArg (fun α : MulAut (CpCubed p) => α (pt p 0 0 1)) h
    simp only [triAut_apply, pt_inj, mul_one, mul_zero, zero_add, add_zero, eq_self, true_and,
      and_true] at hσ hτ
    exact ⟨hσ.1, hσ.2, hτ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The three entries in (3.1). -/
def lamOne (q : Cp2xCpParam p) (x y : ZMod p) : ZMod p × ZMod p × ZMod p :=
  let (a, b, c, s, t) := q.val
  (a * x + s * y + b * (c - s) * (x * (x - 1) / 2), b * x, c * x + t * y)

/-- The number `m` in (3.2). -/
def lamTwo (k : (ZMod p)ˣ) (r q w z x y : ZMod p) : ZMod p :=
  (z - r * y - q * x - w * (x * (x - 1) / 2)) / k

private theorem binom_add (hp : 2 < p) (x x' : ZMod p) :
    (x + x') * (x + x' - 1) / 2 =
      x * (x - 1) / 2 + x' * (x' - 1) / 2 + x * x' := by
  field_simp [two_ne_zero_zmod p hp]
  ring

private theorem lamOne_mul (hp : 2 < p) (q : Cp2xCpParam p) (x y x' y' : ZMod p) :
    let l := lamOne p q x y
    let l' := lamOne p q x' y'
    (l.1 + l'.1 + l.2.2 * l'.2.1, l.2.1 + l'.2.1, l.2.2 + l'.2.2) =
      lamOne p q (x + x') (y + (y' + l.2.1 * x')) := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b * t = 0 at hbt
  simp only [lamOne, binom_add p hp, div_eq_mul_inv, Prod.mk.injEq]
  exact ⟨by linear_combination (x' * y) * hbt, by ring,
    by linear_combination -(x * x') * hbt⟩

private theorem lamTwo_add (hp : 2 < p) (k : (ZMod p)ˣ) (r q w z x y z' x' y' : ZMod p) :
    let m := lamTwo p k r q w z x y
    lamTwo p k r q w (z + (z' + (w * x + r * m) * x')) (x + x')
      (y + (y' + m * x')) = m + lamTwo p k r q w z' x' y' := by
  simp only [lamTwo, binom_add p hp, div_eq_mul_inv]
  ring

/-- Family I of Theorem S. -/
noncomputable def famOne (hp : 2 < p) (q : Cp2xCpParam p) : Subgroup (Hol (CpCubed p)) := by
  let S : Submonoid (Hol (CpCubed p)) :=
    { carrier := {h | ∃ z x y, h = ⟨pt p z x y,
        triAut p (lamOne p q x y).1 (lamOne p q x y).2.1 (lamOne p q x y).2.2⟩}
      mul_mem' := by
        rintro _ _ ⟨z, x, y, rfl⟩ ⟨z', x', y', rfl⟩
        let l := lamOne p q x y
        refine ⟨z + (z' + l.1 * x' + l.2.2 * y'), x + x', y + (y' + l.2.1 * x'),
          SemidirectProduct.ext ?_ ?_⟩
        · simp only [SemidirectProduct.mul_left, MonoidHom.id_apply, triAut_apply, pt_mul, l]
        · let l' := lamOne p q x' y'
          have hAut := triAut_mul p l.1 l.2.1 l.2.2 l'.1 l'.2.1 l'.2.2
          have hEntries := congrArg (fun v : ZMod p × ZMod p × ZMod p => triAut p v.1 v.2.1 v.2.2)
            (lamOne_mul p hp q x y x' y')
          exact hAut.trans hEntries
      one_mem' := by
        rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
        refine ⟨0, 0, 0, SemidirectProduct.ext rfl ?_⟩
        simp [lamOne, triAut_zero] }
  refine { S with inv_mem' := ?_ }
  intro g hg
  exact (Submonoid.powers_le.mpr hg) (mem_powers_iff_mem_zpowers.mpr
    ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)))

/-- Family II of Theorem S. -/
noncomputable def famTwo (hp : 2 < p) (k : (ZMod p)ˣ) (r q w : ZMod p) :
    Subgroup (Hol (CpCubed p)) := by
  let S : Submonoid (Hol (CpCubed p)) :=
    { carrier := {h | ∃ z x y, h = ⟨pt p z x y,
        triAut p (w * x + r * lamTwo p k r q w z x y) (lamTwo p k r q w z x y) 0⟩}
      mul_mem' := by
        rintro _ _ ⟨z, x, y, rfl⟩ ⟨z', x', y', rfl⟩
        let m := lamTwo p k r q w z x y
        refine ⟨z + (z' + (w * x + r * m) * x'), x + x', y + (y' + m * x'),
          SemidirectProduct.ext ?_ ?_⟩
        · simp only [SemidirectProduct.mul_left, MonoidHom.id_apply, triAut_apply, pt_mul, m,
            zero_mul, add_zero]
        · rw [SemidirectProduct.mul_right, triAut_mul, lamTwo_add p hp]
          simp only [zero_mul, add_zero]
          congr 1
          ring
      one_mem' := by
        refine ⟨0, 0, 0, SemidirectProduct.ext rfl ?_⟩
        simp [lamTwo, triAut_zero] }
  refine { S with inv_mem' := ?_ }
  intro g hg
  exact (Submonoid.powers_le.mpr hg) (mem_powers_iff_mem_zpowers.mpr
    ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)))

private theorem mem_point_graph (entry : ZMod p → ZMod p → ZMod p → MulAut (CpCubed p))
    (z x y : ZMod p) (α : MulAut (CpCubed p)) :
    (∃ z' x' y', (⟨pt p z x y, α⟩ : Hol (CpCubed p)) = ⟨pt p z' x' y', entry z' x' y'⟩) ↔
      α = entry z x y := by
  refine ⟨?_, fun h => ⟨z, x, y, SemidirectProduct.ext rfl h⟩⟩
  rintro ⟨z', x', y', h⟩
  obtain ⟨rfl, rfl, rfl⟩ := (pt_inj p).mp (congrArg SemidirectProduct.left h)
  exact congrArg SemidirectProduct.right h

/-- Family I membership is given by the automorphism of (3.1) at the point. -/
theorem mem_famOne (hp : 2 < p) (q : Cp2xCpParam p) (z x y : ZMod p)
    (α : MulAut (CpCubed p)) :
    (⟨pt p z x y, α⟩ : Hol (CpCubed p)) ∈ famOne p hp q ↔
      α = triAut p (lamOne p q x y).1 (lamOne p q x y).2.1 (lamOne p q x y).2.2 := by
  exact mem_point_graph p (fun _ x y =>
    triAut p (lamOne p q x y).1 (lamOne p q x y).2.1 (lamOne p q x y).2.2) z x y α

/-- Family II membership is given by the automorphism of (3.2) at the point. -/
theorem mem_famTwo (hp : 2 < p) (k : (ZMod p)ˣ) (r q w z x y : ZMod p)
    (α : MulAut (CpCubed p)) :
    (⟨pt p z x y, α⟩ : Hol (CpCubed p)) ∈ famTwo p hp k r q w ↔
      α = triAut p (w * x + r * lamTwo p k r q w z x y) (lamTwo p k r q w z x y) 0 := by
  exact mem_point_graph p (fun z x y =>
    triAut p (w * x + r * lamTwo p k r q w z x y) (lamTwo p k r q w z x y) 0) z x y α

private theorem isRegular_of_point_graph {H : Subgroup (Hol (CpCubed p))}
    {entry : ZMod p → ZMod p → ZMod p → MulAut (CpCubed p)}
    (hmem : ∀ z x y α, (⟨pt p z x y, α⟩ : Hol (CpCubed p)) ∈ H ↔ α = entry z x y) :
    IsRegular H := by
  rw [isRegular_iff_bijective]
  simp only [holAct, map_one, mul_one]
  constructor
  · rintro ⟨⟨u, α⟩, hα⟩ ⟨⟨v, β⟩, hβ⟩ (rfl : u = v)
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
    exact Subtype.ext (SemidirectProduct.ext rfl
      (((hmem z x y α).mp hα).trans ((hmem z x y β).mp hβ).symm))
  · intro u
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
    exact ⟨⟨⟨pt p z x y, entry z x y⟩, (hmem z x y _).mpr rfl⟩, rfl⟩

/-- Family I is regular by evaluation at the identity, as in Step 7. -/
theorem famOne_isRegular (hp : 2 < p) (q : Cp2xCpParam p) : IsRegular (famOne p hp q) :=
  isRegular_of_point_graph p (mem_famOne p hp q)

/-- Family II is regular by evaluation at the identity, as in Step 7. -/
theorem famTwo_isRegular (hp : 2 < p) (k : (ZMod p)ˣ) (r q w : ZMod p) :
    IsRegular (famTwo p hp k r q w) :=
  isRegular_of_point_graph p (mem_famTwo p hp k r q w)

/-- Evaluations at `σ` and `τ` recover the parameters of Family I in Step 7. -/
theorem famOne_injective (hp : 2 < p) : Function.Injective (famOne p hp) := by
  rintro ⟨⟨a, b, c, s, t⟩, hbt⟩ ⟨⟨a', b', c', s', t'⟩, hbt'⟩ heq
  let v : Cp2xCpParam p := ⟨(a, b, c, s, t), hbt⟩
  let v' : Cp2xCpParam p := ⟨(a', b', c', s', t'), hbt'⟩
  change famOne p hp v = famOne p hp v' at heq
  have hentries (x y : ZMod p) :
      (lamOne p v x y).1 = (lamOne p v' x y).1 ∧
      (lamOne p v x y).2.1 = (lamOne p v' x y).2.1 ∧
      (lamOne p v x y).2.2 = (lamOne p v' x y).2.2 := by
    let α := triAut p (lamOne p v x y).1 (lamOne p v x y).2.1 (lamOne p v x y).2.2
    have h := (mem_famOne p hp v 0 x y α).mpr rfl
    rw [heq] at h
    exact (triAut_inj p).mp ((mem_famOne p hp v' 0 x y α).mp h)
  have hσ := hentries 1 0
  have hτ := hentries 0 1
  simp only [lamOne, v, v', mul_one, mul_zero, zero_mul, sub_self, zero_div, zero_add,
    add_zero, eq_self, true_and] at hσ hτ
  obtain ⟨rfl, rfl, rfl⟩ := hσ
  obtain ⟨rfl, rfl⟩ := hτ
  rfl

/-- Evaluations at `ρ` and `σ` recover the parameters of Family II in Step 7. -/
theorem famTwo_injective (hp : 2 < p) :
    Function.Injective fun v : (ZMod p)ˣ × ZMod p × ZMod p × ZMod p =>
      famTwo p hp v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  rintro ⟨k, r, q, w⟩ ⟨k', r', q', w'⟩ heq
  change famTwo p hp k r q w = famTwo p hp k' r' q' w' at heq
  have hentries (z x y : ZMod p) :
      w * x + r * lamTwo p k r q w z x y = w' * x + r' * lamTwo p k' r' q' w' z x y ∧
      lamTwo p k r q w z x y = lamTwo p k' r' q' w' z x y := by
    let m := lamTwo p k r q w z x y
    let α := triAut p (w * x + r * m) m 0
    have h := (mem_famTwo p hp k r q w z x y α).mpr rfl
    rw [heq] at h
    have hα := (triAut_inj p).mp ((mem_famTwo p hp k' r' q' w' z x y α).mp h)
    exact ⟨hα.1, hα.2.1⟩
  have hρ := hentries 1 0 0
  simp only [lamTwo, mul_zero, zero_mul, zero_div, sub_zero, zero_add, one_div] at hρ
  have hk : k = k' := Units.ext (inv_injective hρ.2)
  subst k'
  have hr : r = r' := mul_right_cancel₀ (inv_ne_zero (Units.ne_zero k)) hρ.1
  subst r'
  have hσ := hentries 0 1 0
  simp only [lamTwo, mul_zero, mul_one, sub_self, zero_div, sub_zero, zero_sub] at hσ
  have hq : q = q' := neg_injective ((div_left_inj₀ (Units.ne_zero k)).mp hσ.2)
  subst q'
  have hw := add_right_cancel hσ.1
  subst w'
  rfl

/-- The evaluations at `ρ` distinguish the two families in Step 7. -/
theorem famOne_ne_famTwo (hp : 2 < p) (v : Cp2xCpParam p) (k : (ZMod p)ˣ) (r q w : ZMod p) :
    famOne p hp v ≠ famTwo p hp k r q w := by
  intro heq
  rcases v with ⟨⟨a, b, c, s, t⟩, hbt⟩
  have h : (⟨pt p 1 0 0, triAut p 0 0 0⟩ : Hol (CpCubed p)) ∈
      famOne p hp ⟨(a, b, c, s, t), hbt⟩ :=
    (mem_famOne p hp _ 1 0 0 _).mpr (by simp [lamOne])
  rw [heq] at h
  have hB := ((triAut_inj p).mp ((mem_famTwo p hp k r q w 1 0 0 _).mp h)).2.1
  simp only [lamTwo, mul_zero, zero_mul, zero_div, sub_zero, one_div] at hB
  exact inv_ne_zero (Units.ne_zero k) hB.symm

end SkewBraces.OrderP3
