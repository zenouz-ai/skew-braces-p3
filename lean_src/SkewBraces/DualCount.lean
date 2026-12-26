import SkewBraces.FamilyCp2xCp

set_option linter.style.header false

/-!
# Counting equivalence classes by a twist

Lemma D counts `S`-classes on each `δ`-fiber using a coarser relation `R` on `δ ≠ 0`
and a family of `S`-preserving shifts `τ`. It also defines the parameter twist (5.2)
for `C_{p²} × C_p`.
-/

namespace SkewBraces.OrderP3

private theorem card_quot_fiber_ne_zero {X F : Type*} [Field F] (R S : X → X → Prop)
    (hR : Equivalence R) (hS : Equivalence S) (δ : X → F)
    (hSδ : ∀ x y, S x y → δ x = δ y)
    (hRS : ∀ x y, δ x ≠ 0 → δ x = δ y → (S x y ↔ R x y))
    (hscale : ∀ x, δ x ≠ 0 → ∀ d ≠ 0, ∃ y, R x y ∧ δ y = d)
    {d : F} (hd : d ≠ 0) :
    Nat.card (Quot fun x y : {x // δ x = d} => S x.val y.val) =
      Nat.card (Quot fun x y : {x // δ x ≠ 0} => R x.val y.val) := by
  let sS : Setoid {x // δ x = d} :=
    ⟨fun a b => S a.val b.val,
      ⟨fun _ => hS.refl _, fun h => hS.symm h, fun h₁ h₂ => hS.trans h₁ h₂⟩⟩
  let sR : Setoid {x // δ x ≠ 0} :=
    ⟨fun a b => R a.val b.val,
      ⟨fun _ => hR.refl _, fun h => hR.symm h, fun h₁ h₂ => hR.trans h₁ h₂⟩⟩
  let f : Quotient sS → Quotient sR :=
    Quotient.lift (fun x => Quotient.mk sR ⟨x.val, by rw [x.property]; exact hd⟩) fun x y hxy =>
      Quotient.sound ((hRS x.val y.val (by rw [x.property]; exact hd) (hSδ x.val y.val hxy)).mp hxy)
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ hq
    induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
    have hRxy : R x.val y.val := Quotient.exact hq
    exact Quotient.sound
      ((hRS x.val y.val (by rw [x.property]; exact hd) (x.property.trans y.property.symm)).mpr hRxy)
  · intro q
    induction q using Quotient.ind with | _ x =>
    obtain ⟨y, hxy, hy⟩ := hscale x.val x.property d hd
    exact ⟨Quotient.mk sS ⟨y, hy⟩, (Quotient.sound (s := sR) hxy).symm⟩

/-- Lemma D: every `δ`-fiber has the same number of `S`-classes as `R`-classes on `δ ≠ 0`. -/
theorem card_quot_fiber {X F : Type*} [Finite X] [Field F] (R S : X → X → Prop)
    (hR : Equivalence R) (hS : Equivalence S) (δ : X → F)
    (hSδ : ∀ x y, S x y → δ x = δ y)
    (hRS : ∀ x y, δ x ≠ 0 → δ x = δ y → (S x y ↔ R x y))
    (hscale : ∀ x, δ x ≠ 0 → ∀ d ≠ 0, ∃ y, R x y ∧ δ y = d)
    (τ : F → Equiv.Perm X) (hτ : ∀ d x, δ (τ d x) = δ x + d)
    (hτS : ∀ d x y, S x y ↔ S (τ d x) (τ d y)) (d : F) :
    Nat.card (Quot fun x y : {x // δ x = d} => S x.val y.val) =
      Nat.card (Quot fun x y : {x // δ x ≠ 0} => R x.val y.val) := by
  by_cases hd : d = 0
  · subst hd
    let e : {x // δ x = 0} ≃ {x // δ x = 1} :=
      { toFun := fun x => ⟨τ 1 x.val, by rw [hτ, x.property, zero_add]⟩
        invFun := fun y => ⟨(τ 1).symm y.val, by
          have h := hτ 1 ((τ 1).symm y.val)
          rw [Equiv.apply_symm_apply, y.property] at h
          simpa using h.symm⟩
        left_inv := fun x => Subtype.ext ((τ 1).symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext ((τ 1).apply_symm_apply y.val) }
    rw [Nat.card_congr
      (Quot.congr (rb := fun x y : {x // δ x = 1} => S x.val y.val) e fun x y => hτS 1 x.val y.val)]
    exact card_quot_fiber_ne_zero R S hR hS δ hSδ hRS hscale one_ne_zero
  · exact card_quot_fiber_ne_zero R S hR hS δ hSδ hRS hscale hd

/-- Lemma D: `n` classes on each fiber `δ = d`, `d ≠ 0`, make `(|F| - 1) * n` on `δ ≠ 0`. -/
theorem card_quot_ne_zero {X F : Type*} [Finite X] [Field F] [Finite F] (S : X → X → Prop)
    (δ : X → F) (hSδ : ∀ x y, S x y → δ x = δ y) (n : ℕ)
    (hn : ∀ d ≠ 0, Nat.card (Quot fun x y : {x // δ x = d} => S x.val y.val) = n) :
    Nat.card (Quot fun x y : {x // δ x ≠ 0} => S x.val y.val) = (Nat.card F - 1) * n := by
  have hmk : ∀ (d₁ d₂ : {d : F // d ≠ 0}) (x : {x // δ x = d₁.val}) (y : {x // δ x = d₂.val}),
      d₁ = d₂ → S x.val y.val →
      (⟨d₁, Quot.mk _ x⟩ : Σ d : {d : F // d ≠ 0},
          Quot fun a b : {a // δ a = d.val} => S a.val b.val) =
        ⟨d₂, Quot.mk _ y⟩ := by
    rintro d₁ _ x y rfl hxy
    exact congrArg (Sigma.mk d₁) (Quot.sound hxy)
  let e : Quot (fun x y : {x // δ x ≠ 0} => S x.val y.val) ≃
      Σ d : {d : F // d ≠ 0}, Quot (fun x y : {x // δ x = d.val} => S x.val y.val) :=
    { toFun := Quot.lift (fun x => ⟨⟨δ x.val, x.property⟩, Quot.mk _ ⟨x.val, rfl⟩⟩) fun x y hxy =>
        hmk ⟨δ x.val, x.property⟩ ⟨δ y.val, y.property⟩ ⟨x.val, rfl⟩ ⟨y.val, rfl⟩
          (Subtype.ext (hSδ x.val y.val hxy)) hxy
      invFun := fun ⟨d, q⟩ =>
        Quot.lift
          (fun x : {x // δ x = d.val} => Quot.mk _ ⟨x.val, by rw [x.property]; exact d.property⟩)
          (fun _ _ hxy => Quot.sound hxy) q
      left_inv := fun q => by
        induction q using Quot.ind with | _ x => rfl
      right_inv := by
        rintro ⟨⟨d, hd⟩, q⟩
        induction q using Quot.ind with | _ x =>
        rcases x with ⟨x, hx⟩
        dsimp at hx
        subst hx
        rfl }
  have : Fintype {d : F // d ≠ 0} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma,
    Finset.sum_congr rfl fun d _ => hn d.val d.property,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (unitsEquivNeZero : Fˣ ≃ {d : F // d ≠ 0}), Nat.card_units]

variable (p : ℕ) [Fact p.Prime]

/-- The substitution (5.2). It needs `2 < p` only where it is used. -/
def twistParam (d : ZMod p) : Equiv.Perm (Cp2xCpParam p) where
  toFun q := ⟨(q.val.1 + q.val.2.1 * d / 2, q.val.2.1,
    q.val.2.2.1 + d / 2, q.val.2.2.2.1 - d / 2, q.val.2.2.2.2), q.property⟩
  invFun q := ⟨(q.val.1 + q.val.2.1 * (-d) / 2, q.val.2.1,
    q.val.2.2.1 + (-d) / 2, q.val.2.2.2.1 - (-d) / 2, q.val.2.2.2.2), q.property⟩
  left_inv q := by
    rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, true_and, and_true]
    exact ⟨by ring, by ring, by ring⟩
  right_inv q := by
    rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, true_and, and_true]
    exact ⟨by ring, by ring, by ring⟩

/-- Coordinates of the twist substitution (5.2). -/
theorem twistParam_val (d : ZMod p) (q : Cp2xCpParam p) :
    (twistParam p d q).val = (q.val.1 + q.val.2.1 * d / 2, q.val.2.1,
      q.val.2.2.1 + d / 2, q.val.2.2.2.1 - d / 2, q.val.2.2.2.2) :=
  rfl

/-- The difference `c - s` of a parameter. -/
def paramDelta (q : Cp2xCpParam p) : ZMod p :=
  q.val.2.2.1 - q.val.2.2.2.1

/-- The twist adds `d` to `c - s`. -/
theorem twistParam_delta (hp : 2 < p) (d : ZMod p) (q : Cp2xCpParam p) :
    paramDelta p (twistParam p d q) = paramDelta p q + d := by
  have h2 := two_ne_zero_zmod p hp
  have h := congrArg (fun v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p =>
    v.2.2.1 - v.2.2.2.1) (twistParam_val p d q)
  refine h.trans ?_
  simp only [paramDelta]
  field_simp [h2]
  ring

end SkewBraces.OrderP3
