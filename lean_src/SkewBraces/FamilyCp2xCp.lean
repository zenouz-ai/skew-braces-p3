import SkewBraces.AutCp2xCp

set_option linter.style.header false

/-!
# The five-parameter family for `C_{p²} × C_p`

Steps 7–9 of the order-`p³` plan construct the family and prove regularity and distinctness.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- Parameters `(a, b, c, s, t)` with `b * t = 0` for Step 7. -/
def Cp2xCpParam :=
  {q : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p // q.2.1 * q.2.2.2.2 = 0}

/-- The parameter space for Steps 7–9 has `(2 * p - 1) * p ^ 3` elements. -/
theorem card_param : Nat.card (Cp2xCpParam p) = (2 * p - 1) * p ^ 3 := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let split : Cp2xCpParam p ≃
      (ZMod p ⊕ {b : ZMod p // b ≠ 0}) × ZMod p × ZMod p × ZMod p :=
    { toFun := fun ⟨(a, b, c, s, t), _⟩ =>
        (if hb : b = 0 then Sum.inl t else Sum.inr ⟨b, hb⟩, a, c, s)
      invFun := fun
        | (Sum.inl t, a, c, s) => ⟨(a, 0, c, s, t), zero_mul _⟩
        | (Sum.inr b, a, c, s) => ⟨(a, b, c, s, 0), mul_zero _⟩
      left_inv := by
        rintro ⟨⟨a, b, c, s, t⟩, hbt⟩
        change b * t = 0 at hbt
        apply Subtype.ext
        obtain rfl | hb := eq_or_ne b 0
        · simp
        · have ht := (mul_eq_zero.mp hbt).resolve_left hb
          subst t
          simp [hb]
      right_inv := by
        rintro ⟨t | b, a, c, s⟩
        · simp
        · simp [b.property] }
  have hsum : p + (p - 1) = 2 * p - 1 := by omega
  rw [Nat.card_congr split, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_sum,
    ← Nat.card_congr (unitsEquivNeZero : (ZMod p)ˣ ≃ {b : ZMod p // b ≠ 0}),
    Nat.card_units, Nat.card_zmod, hsum]
  ring

/-- The map `λ(x, y)` of formula (3.1) for Step 7. -/
noncomputable def cp2xCpLam (q : Cp2xCpParam p) (x y : ZMod p) : MulAut (Cp2xCp p) :=
  let (a, b, c, s, t) := q.val
  sylAut p (a * x + s * y + b * (c - s) * (x * (x - 1) / 2)) (b * x) (c * x + t * y)

/-- At `e₁`, the map recovers `(a, b, c)` for Step 9. -/
theorem cp2xCpLam_e1 (q : Cp2xCpParam p) :
    cp2xCpLam p q 1 0 = sylAut p q.val.1 q.val.2.1 q.val.2.2.1 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  simp [cp2xCpLam]

/-- At `e₂`, the map recovers `(s, 0, t)` for Step 9. -/
theorem cp2xCpLam_e2 (q : Cp2xCpParam p) :
    cp2xCpLam p q 0 1 = sylAut p q.val.2.2.2.1 0 q.val.2.2.2.2 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  simp [cp2xCpLam]

/-- The map satisfies the multiplication law in Step 7. -/
theorem cp2xCpLam_mul (hp : 2 < p) (q : Cp2xCpParam p) (x y x' y' : ZMod p) :
    cp2xCpLam p q x y * cp2xCpLam p q x' y' =
      cp2xCpLam p q (x + x') (y + y' + q.val.2.1 * x * x') := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b * t = 0 at hbt
  have hTwo := two_ne_zero_zmod p hp
  have hbinom : (x + x') * (x + x' - 1) / 2 =
      x * (x - 1) / 2 + x' * (x' - 1) / 2 + x * x' := by
    field_simp [hTwo]
    ring
  simp only [cp2xCpLam, sylAut_mul, hbinom, div_eq_mul_inv]
  congr 1
  · linear_combination (x' * y) * hbt
  · ring
  · linear_combination -(x * x') * hbt

private theorem cp2xCpLam_apply (q : Cp2xCpParam p) (x y : ZMod p)
    (v : Cp2xCp p) :
    redP p (toAdd ((cp2xCpLam p q x y) v).1) = redP p (toAdd v.1) ∧
      toAdd ((cp2xCpLam p q x y) v).2 = toAdd v.2 + q.val.2.1 * x * redP p (toAdd v.1) := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  have hv : v = (ofAdd (toAdd v.1), ofAdd (toAdd v.2)) := by simp
  simp only [cp2xCpLam]
  rw [hv, sylAut_apply]
  simp [redP_mulP]

/-- The graph of the map on `C_{p²} × C_p` is a subgroup by Step 7. -/
noncomputable def cp2xCpSubgroup (hp : 2 < p) (q : Cp2xCpParam p) :
    Subgroup (Hol (Cp2xCp p)) := by
  let S : Submonoid (Hol (Cp2xCp p)) :=
    { carrier := {h | h.right = cp2xCpLam p q (redP p (toAdd h.left.1)) (toAdd h.left.2)}
      one_mem' := by
        rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
        simpa [cp2xCpLam] using (sylAut_zero p).symm
      mul_mem' := by
        rintro g h (hg : g.right = _) (hh : h.right = _)
        have haction := cp2xCpLam_apply p q (redP p (toAdd g.left.1)) (toAdd g.left.2) h.left
        change (g * h).right =
          cp2xCpLam p q (redP p (toAdd (g * h).left.1)) (toAdd (g * h).left.2)
        simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, MonoidHom.id_apply,
          hg, hh, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add, haction.1, haction.2]
        rw [cp2xCpLam_mul p hp, add_assoc] }
  refine { S with inv_mem' := ?_ }
  intro g hg
  exact (Submonoid.powers_le.mpr hg) (mem_powers_iff_mem_zpowers.mpr
    ((Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)))

/-- Membership in the subgroup of Step 7 is the graph condition. -/
theorem mem_cp2xCpSubgroup (hp : 2 < p) (q : Cp2xCpParam p) (h : Hol (Cp2xCp p)) :
    h ∈ cp2xCpSubgroup p hp q ↔
      h.right = cp2xCpLam p q (redP p (toAdd h.left.1)) (toAdd h.left.2) :=
  Iff.rfl

/-- The graph subgroup is regular by Step 8. -/
theorem cp2xCpSubgroup_isRegular (hp : 2 < p) (q : Cp2xCpParam p) :
    IsRegular (cp2xCpSubgroup p hp q) := by
  rw [isRegular_iff_bijective]
  simp only [holAct, map_one, mul_one]
  constructor
  · intro g h hleft
    change g.val.left = h.val.left at hleft
    have hg := (mem_cp2xCpSubgroup p hp q g.val).mp g.property
    have hh := (mem_cp2xCpSubgroup p hp q h.val).mp h.property
    exact Subtype.ext (SemidirectProduct.ext hleft (by rw [hg, hh, hleft]))
  · intro v
    let h : Hol (Cp2xCp p) := ⟨v, cp2xCpLam p q (redP p (toAdd v.1)) (toAdd v.2)⟩
    exact ⟨⟨h, (mem_cp2xCpSubgroup p hp q h).mpr rfl⟩, rfl⟩

/-- The subgroup determines its five parameters by Step 9. -/
theorem cp2xCpSubgroup_injective (hp : 2 < p) :
    Function.Injective (cp2xCpSubgroup p hp) := by
  intro q q' heq
  have hlam (v : Cp2xCp p) :
      cp2xCpLam p q (redP p (toAdd v.1)) (toAdd v.2) =
        cp2xCpLam p q' (redP p (toAdd v.1)) (toAdd v.2) := by
    let h : Hol (Cp2xCp p) := ⟨v, cp2xCpLam p q (redP p (toAdd v.1)) (toAdd v.2)⟩
    have hh : h ∈ cp2xCpSubgroup p hp q := (mem_cp2xCpSubgroup p hp q h).mpr rfl
    rw [heq] at hh
    exact (mem_cp2xCpSubgroup p hp q' h).mp hh
  have h₁ : cp2xCpLam p q 1 0 = cp2xCpLam p q' 1 0 := by
    simpa only [toAdd_ofAdd, toAdd_one, map_one] using hlam (ofAdd 1, 1)
  have h₂ : cp2xCpLam p q 0 1 = cp2xCpLam p q' 0 1 := by
    simpa only [toAdd_ofAdd, toAdd_one, map_zero] using hlam (1, ofAdd 1)
  rw [cp2xCpLam_e1, cp2xCpLam_e1] at h₁
  rw [cp2xCpLam_e2, cp2xCpLam_e2] at h₂
  have habc := @sylAut_injective p _ (q.val.1, q.val.2.1, q.val.2.2.1)
    (q'.val.1, q'.val.2.1, q'.val.2.2.1) h₁
  have hst := @sylAut_injective p _ (q.val.2.2.2.1, 0, q.val.2.2.2.2)
    (q'.val.2.2.2.1, 0, q'.val.2.2.2.2) h₂
  simp only [Prod.mk.injEq] at habc hst
  obtain ⟨ha, hb, hc⟩ := habc
  obtain ⟨hs, _, ht⟩ := hst
  apply Subtype.ext
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc (Prod.ext hs ht)))

end SkewBraces.OrderP3
