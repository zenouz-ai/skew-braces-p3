import SkewBraces.FamilyCp2xCp

set_option linter.style.header false

/-!
# Action of `Aut(C_{p²} × C_p)` on the five-parameter family

Step 13 of the order-`p³` plan: conjugation of elements of the Sylow `p`-subgroup
by matrices in `Aut(C_{p²} × C_p)`, the induced transformation of the five parameters
`(a, b, c, s, t)` for regular subgroups, and the semi-invariants `c - s` and `D = a t - c s`
of formula (7.1).
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- Conjugation of a Sylow element `(A, B, C)` by an automorphism matrix (Step 13). -/
theorem autMat_mul_sylAut_mul_inv (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ)
    (A B C : ZMod p) :
    autMat p l r m n * sylAut p A B C * (autMat p l r m n)⁻¹ =
      sylAut p (A - m / n * C + r / redP p l * B) (n / redP p l * B) (redP p l / n * C) := by
  rw [mul_inv_eq_iff_eq_mul]
  have hl : redP p (l : ZMod (p ^ 2)) ≠ 0 := (isUnit_iff_redP_ne_zero p _).mp l.isUnit
  have hn : (n : ZMod p) ≠ 0 := Units.ne_zero n
  refine MulEquiv.ext fun g => ?_
  have hg : g = (ofAdd (toAdd g.1), ofAdd (toAdd g.2)) := by simp
  rw [hg, MulAut.mul_apply, MulAut.mul_apply, sylAut_apply, autMat_apply, autMat_apply,
    sylAut_apply]
  apply Prod.ext
  · refine congrArg ofAdd ?_
    rw [mul_add, mul_comm (l : ZMod (p ^ 2)) (mulP p _), mulP_mul, add_assoc, add_assoc,
      ← (mulP p).map_add, ← (mulP p).map_add]
    congr 2
    simp only [map_add, map_mul, redP_mulP, add_zero]
    field_simp
    ring
  · refine congrArg ofAdd ?_
    simp only [map_add, map_mul, redP_mulP, add_zero]
    field_simp
    ring

/-- The parameters `(a', b', c', s', t')` of Step 13, for the matrix `(l, r p; m, n)` with `l`
read modulo `p`. -/
noncomputable def cp2xCpConjParam (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ)
    (q : Cp2xCpParam p) : Cp2xCpParam p :=
  ⟨let (a, b, c, s, t) := q.val;
    (a / l - (c + s) * m / (l * n) + t * m ^ 2 / (l * n ^ 2)
        + b * (c - s) / (2 * l) * (1 / l - 1) + r * b / l ^ 2,
      b * n / l ^ 2,
      c / n - t * m / n ^ 2,
      s / n - t * m / n ^ 2,
      t * l / n ^ 2), by
    have h : q.val.2.1 * q.val.2.2.2.2 = 0 := q.property
    change q.val.2.1 * n / l ^ 2 * (q.val.2.2.2.2 * l / n ^ 2) = 0
    linear_combination (n / l ^ 2 * (l / n ^ 2) : ZMod p) * h⟩

/-- Conjugating `cp2xCpSubgroup` by a matrix automorphism transforms its parameters (Step 13). -/
theorem cp2xCpSubgroup_map_conj (hp : 2 < p) (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ)
    (q : Cp2xCpParam p) :
    (cp2xCpSubgroup p hp q).map
        (MulAut.conj (SemidirectProduct.inr (autMat p l r m n) : Hol (Cp2xCp p))).toMonoidHom =
      cp2xCpSubgroup p hp (cp2xCpConjParam p (Units.map (redP p) l) r m n q) := by
  let α := autMat p l r m n
  let q' := cp2xCpConjParam p (Units.map (redP p) l) r m n q
  have hle : (cp2xCpSubgroup p hp q).map (autConjHom α) ≤ cp2xCpSubgroup p hp q' := by
    rw [Subgroup.map_le_iff_le_comap]
    intro h hh
    change autConjHom α h ∈ cp2xCpSubgroup p hp q'
    rw [mem_cp2xCpSubgroup] at hh ⊢
    rw [autConjHom_apply, hh]
    have hα : α h.left =
        (ofAdd ((l : ZMod (p ^ 2)) * toAdd h.left.1 + mulP p (r * toAdd h.left.2)),
          ofAdd (m * redP p (toAdd h.left.1) + (n : ZMod p) * toAdd h.left.2)) := by
      simpa only [ofAdd_toAdd] using autMat_apply p l r m n (toAdd h.left.1) (toAdd h.left.2)
    rw [hα]
    simp only [toAdd_ofAdd, map_add, map_mul, redP_mulP, add_zero]
    rcases q with ⟨⟨a, b, c, s, t⟩, _⟩
    have hl : redP p (l : ZMod (p ^ 2)) ≠ 0 := (isUnit_iff_redP_ne_zero p _).mp l.isUnit
    have hn : (n : ZMod p) ≠ 0 := Units.ne_zero n
    have h2 := two_ne_zero_zmod p hp
    simp only [α, q', cp2xCpLam, cp2xCpConjParam, autMat_mul_sylAut_mul_inv, Units.coe_map,
      MonoidHom.coe_ofClass]
    congr 1
    · field_simp
      ring
    · field_simp
    · field_simp
      ring
  have hcard : Nat.card (cp2xCpSubgroup p hp q') ≤
      Nat.card ((cp2xCpSubgroup p hp q).map (autConjHom α)) := by
    rw [← Nat.card_congr ((cp2xCpSubgroup p hp q).equivMapOfInjective
        (autConjHom α) (MulAut.conj _).injective).toEquiv,
      card_eq_of_isRegular (cp2xCpSubgroup_isRegular p hp q'),
      card_eq_of_isRegular (cp2xCpSubgroup_isRegular p hp q)]
  exact Subgroup.eq_of_le_of_card_ge hle hcard

/-- Two subgroups in the family are `Aut`-conjugate iff their parameters match by Step 13. -/
theorem autConj_cp2xCpSubgroup_iff (hp : 2 < p) (q q' : Cp2xCpParam p) :
    AutConj (Cp2xCp p) (cp2xCpSubgroup p hp q) (cp2xCpSubgroup p hp q') ↔
      ∃ (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ), q' = cp2xCpConjParam p l r m n q := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨⟨l, r, m, n⟩, rfl⟩ := (autMat_bijective p).surjective α
    refine ⟨Units.map (redP p) l, r, m, n, ?_⟩
    apply cp2xCpSubgroup_injective p hp
    exact hα.trans (cp2xCpSubgroup_map_conj p hp l r m n q)
  · rintro ⟨l, r, m, n, rfl⟩
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let x : ZMod (p ^ 2) := ((l : ZMod p).val : ZMod (p ^ 2))
    have hxred : redP p x = (l : ZMod p) := by
      simp [x]
    have hx : IsUnit x := (isUnit_iff_redP_ne_zero p x).mpr (hxred.symm ▸ Units.ne_zero l)
    have hL : Units.map (redP p) hx.unit = l := Units.ext (by simpa using hxred)
    refine ⟨autMat p hx.unit r m n, ?_⟩
    rw [cp2xCpSubgroup_map_conj, hL]

/-- Transformation law for `c - s` under conjugation (Step 13, formula (7.1)). -/
theorem cp2xCpConjParam_sub (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ)
    (q : Cp2xCpParam p) :
    (cp2xCpConjParam p l r m n q).val.2.2.1 - (cp2xCpConjParam p l r m n q).val.2.2.2.1 =
      (q.val.2.2.1 - q.val.2.2.2.1) / n := by
  rcases q with ⟨⟨a, b, c, s, t⟩, _⟩
  simp only [cp2xCpConjParam]
  ring

/-- Transformation law for `D = a t - c s` when `b = 0` (Step 13, formula (7.1)). -/
theorem cp2xCpConjParam_det (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ)
    (q : Cp2xCpParam p) (hb : q.val.2.1 = 0) :
    (cp2xCpConjParam p l r m n q).val.1 * (cp2xCpConjParam p l r m n q).val.2.2.2.2 -
        (cp2xCpConjParam p l r m n q).val.2.2.1 * (cp2xCpConjParam p l r m n q).val.2.2.2.1 =
      (q.val.1 * q.val.2.2.2.2 - q.val.2.2.1 * q.val.2.2.2.1) / n ^ 2 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, _⟩
  change b = 0 at hb
  subst hb
  have hl : (l : ZMod p) ≠ 0 := Units.ne_zero l
  have hn : (n : ZMod p) ≠ 0 := Units.ne_zero n
  simp only [cp2xCpConjParam, zero_mul, zero_div, mul_zero, add_zero]
  field_simp
  ring

end SkewBraces.OrderP3
