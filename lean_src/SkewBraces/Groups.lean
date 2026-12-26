import Mathlib

/-!
# Groups of order p³

Constructs all five groups of order `p³` (`Cp3`, `Cp2xCp`, `CpCubed`, `M1`, `M2`),
proves their orders, non-abelianness of `M1` and `M2`, and conjugation relations.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

/-- Cyclic group of order `n`, written multiplicatively. -/
abbrev Cyc (n : ℕ) := Multiplicative (ZMod n)

abbrev Cp3 := Cyc (p ^ 3)
abbrev Cp2xCp := Cyc (p ^ 2) × Cyc p
abbrev CpCubed := Cyc p × Cyc p × Cyc p

omit [Fact p.Prime] in
private theorem p_mul_p_eq_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]

/-- The automorphism `σ ↦ σ^(1+p)` of `C_{p²}`, with inverse `σ ↦ σ^(1-p)` since
`(1 + p)(1 - p) = 1 - p² = 1` in `ℤ/p²ℤ`. -/
def powOnePlusP : MulAut (Cyc (p ^ 2)) where
  toFun x := Multiplicative.ofAdd ((1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd ((1 - (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)
  left_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc]
    have hmul : (1 - (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2))) = 1 := by
      calc
        (1 - (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2)))
            = 1 - (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
        _ = 1 := by rw [p_mul_p_eq_zero, sub_zero]
    rw [hmul, one_mul, ofAdd_toAdd]
  right_inv x := by
    simp only [toAdd_ofAdd, ← mul_assoc]
    have hmul : (1 + (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2))) = 1 := by
      calc
        (1 + (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2)))
            = 1 - (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
        _ = 1 := by rw [p_mul_p_eq_zero, sub_zero]
    rw [hmul, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    simp [mul_add]

omit [Fact p.Prime] in
theorem powOnePlusP_pow (n : ℕ) (x : Cyc (p ^ 2)) :
    ((powOnePlusP p) ^ n) x =
      Multiplicative.ofAdd ((1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        Multiplicative.toAdd x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (powOnePlusP p) n, MulAut.mul_apply, ih]
    change Multiplicative.ofAdd
      ((1 + (p : ZMod (p ^ 2))) *
        ((1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)) = _
    congr 1
    calc
      (1 + (p : ZMod (p ^ 2))) *
          ((1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)
          = (1 + ((n : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) +
              (n : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) *
              Multiplicative.toAdd x := by ring
      _ = (1 + ((n + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * Multiplicative.toAdd x := by
            rw [p_mul_p_eq_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

omit [Fact p.Prime] in
theorem powOnePlusP_pow_p : (powOnePlusP p) ^ p = 1 := by
  ext x
  rw [powOnePlusP_pow, p_mul_p_eq_zero, add_zero, one_mul, ofAdd_toAdd]
  rfl

/-- `C_p → Aut(C_{p²})`, sending the generator `1` to `powOnePlusP p` (`σ ↦ σ^(1+p)`). -/
def actM2 : Cyc p →* MulAut (Cyc (p ^ 2)) where
  toFun τ := (powOnePlusP p) ^ (Multiplicative.toAdd τ).val
  map_one' := by
    change (powOnePlusP p) ^ (0 : ZMod p).val = 1
    simp
  map_mul' a b := by
    change (powOnePlusP p) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
      (powOnePlusP p) ^ (Multiplicative.toAdd a).val *
        (powOnePlusP p) ^ (Multiplicative.toAdd b).val
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) p
    set m := (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val
    calc
      (powOnePlusP p) ^ (m % p)
          = ((powOnePlusP p) ^ p) ^ (m / p) * (powOnePlusP p) ^ (m % p) := by
              rw [powOnePlusP_pow_p, one_pow, one_mul]
      _ = (powOnePlusP p) ^ (p * (m / p) + m % p) := by rw [← pow_mul, ← pow_add]
      _ = (powOnePlusP p) ^ m := by rw [hdiv]

theorem actM2_gen : actM2 p (Multiplicative.ofAdd 1) = powOnePlusP p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  change (powOnePlusP p) ^ (1 : ZMod p).val = powOnePlusP p
  rw [h1, pow_one]

/-- M₂ = C_{p²} ⋊ C_p, the non-abelian group of exponent p². -/
abbrev M2 := Cyc (p ^ 2) ⋊[actM2 p] Cyc p

instance instFiniteM2 : Finite (M2 p) :=
  Finite.of_equiv _ (SemidirectProduct.equivProd (φ := actM2 p)).symm

private theorem semidirect_conj_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (g : G) (n : N) :
    (SemidirectProduct.inr g : N ⋊[φ] G) * SemidirectProduct.inl n *
      (SemidirectProduct.inr g)⁻¹ = SemidirectProduct.inl (φ g n) := by
  apply SemidirectProduct.ext <;> simp

/-- Presentation relation in `M₂`: `τ σ τ⁻¹ = σ^(1 + p)`. -/
theorem m2_conj_gen :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : M2 p) *
      SemidirectProduct.inl (Multiplicative.ofAdd 1) *
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
    (SemidirectProduct.inl (Multiplicative.ofAdd 1) : M2 p) ^ (1 + p) := by
  rw [semidirect_conj_inl, actM2_gen, ← map_pow SemidirectProduct.inl]
  congr 1
  change Multiplicative.ofAdd ((1 + (p : ZMod (p ^ 2))) * 1) =
    (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (1 + p)
  rw [mul_one, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- `M₂` is non-abelian for every prime `p`. -/
theorem m2_not_comm : ¬ ∀ a b : M2 p, a * b = b * a := by
  intro hcomm
  have h1 : (SemidirectProduct.inl (Multiplicative.ofAdd 1) : M2 p) ^ (1 + p) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
    rw [← m2_conj_gen p, hcomm, inv_mul_cancel_left]
  have h2 : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (1 + p) =
      Multiplicative.ofAdd (1 : ZMod (p ^ 2)) := by
    have hleft := congrArg SemidirectProduct.left h1
    rw [← map_pow SemidirectProduct.inl, SemidirectProduct.left_inl,
      SemidirectProduct.left_inl] at hleft
    exact hleft
  have h3 : ((1 + p : ℕ) : ZMod (p ^ 2)) = 1 := by
    have := congrArg Multiplicative.toAdd h2
    simpa using this
  have hp0 : (p : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one] at h3
    exact add_eq_left.mp h3
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd (Fact.out : p.Prime).pos hdvd
  have hgt : 1 < p := (Fact.out : p.Prime).one_lt
  nlinarith

/-- The shear automorphism `(x, y) ↦ (x + t·y, y)` (additively) of `C_p × C_p`. -/
def shearAut (t : ZMod p) : MulAut (Cyc p × Cyc p) where
  toFun xy := (Multiplicative.ofAdd (Multiplicative.toAdd xy.1 + t * Multiplicative.toAdd xy.2),
    xy.2)
  invFun xy := (Multiplicative.ofAdd (Multiplicative.toAdd xy.1 - t * Multiplicative.toAdd xy.2),
    xy.2)
  left_inv xy := by
    ext <;> simp
  right_inv xy := by
    ext <;> simp
  map_mul' a b := by
    apply Prod.ext
    · change Multiplicative.ofAdd
          ((Multiplicative.toAdd a.1 + Multiplicative.toAdd b.1) +
            t * (Multiplicative.toAdd a.2 + Multiplicative.toAdd b.2)) =
        Multiplicative.ofAdd
          ((Multiplicative.toAdd a.1 + t * Multiplicative.toAdd a.2) +
            (Multiplicative.toAdd b.1 + t * Multiplicative.toAdd b.2))
      congr 1
      ring
    · rfl

/-- `C_p → Aut(C_p × C_p)`, `τ ↦ ((x, y) ↦ (x + y, y))` (additively). -/
def actM1 : Cyc p →* MulAut (Cyc p × Cyc p) where
  toFun τ := shearAut p (Multiplicative.toAdd τ)
  map_one' := by
    ext xy <;> simp [shearAut]
  map_mul' a b := by
    ext xy
    · change Multiplicative.ofAdd
          (Multiplicative.toAdd xy.1 +
            (Multiplicative.toAdd a + Multiplicative.toAdd b) * Multiplicative.toAdd xy.2) =
        Multiplicative.ofAdd
          ((Multiplicative.toAdd xy.1 + Multiplicative.toAdd b * Multiplicative.toAdd xy.2) +
            Multiplicative.toAdd a * Multiplicative.toAdd xy.2)
      congr 1
      ring
    · rfl

/-- M₁ = (C_p × C_p) ⋊ C_p, the Heisenberg group (exponent p for p odd). -/
abbrev M1 := (Cyc p × Cyc p) ⋊[actM1 p] Cyc p

instance instFiniteM1 : Finite (M1 p) :=
  Finite.of_equiv _ (SemidirectProduct.equivProd (φ := actM1 p)).symm

/-- Presentation relations in `M₁`: `τ y τ⁻¹ = x y` and `x` is central. -/
theorem m1_conj_y :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : M1 p) *
      SemidirectProduct.inl (1, Multiplicative.ofAdd 1) *
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
    SemidirectProduct.inl (Multiplicative.ofAdd 1, 1) *
      SemidirectProduct.inl (1, Multiplicative.ofAdd 1) := by
  rw [semidirect_conj_inl, ← map_mul]
  congr 1
  apply Prod.ext <;> simp [actM1, shearAut]

theorem m1_comm_x_tau :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : M1 p) *
      SemidirectProduct.inl (Multiplicative.ofAdd 1, 1) *
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
    SemidirectProduct.inl (Multiplicative.ofAdd 1, 1) := by
  rw [semidirect_conj_inl]
  congr 1
  apply Prod.ext <;> simp [actM1, shearAut]

/-- `M₁` is non-abelian for every prime `p`. -/
theorem m1_not_comm : ¬ ∀ a b : M1 p, a * b = b * a := by
  intro hcomm
  have h1 : (SemidirectProduct.inl (Multiplicative.ofAdd 1, 1) : M1 p) *
      SemidirectProduct.inl (1, Multiplicative.ofAdd 1) =
      SemidirectProduct.inl (1, Multiplicative.ofAdd 1) := by
    rw [← m1_conj_y p, hcomm, inv_mul_cancel_left]
  have h2 : (SemidirectProduct.inl (Multiplicative.ofAdd 1, 1) : M1 p) = 1 :=
    mul_eq_right.mp h1
  have := congrArg (fun g : M1 p => Multiplicative.toAdd g.left.1) h2
  simp at this

/-! ### Group orders (all five groups have order `p³`) -/

theorem card_Cp3 : Nat.card (Cp3 p) = p ^ 3 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 (Fact.out : p.Prime).ne_zero⟩
  simp [Cp3, Cyc]

theorem card_Cp2xCp : Nat.card (Cp2xCp p) = p ^ 3 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_prod]
  change Nat.card (Cyc (p ^ 2)) * Nat.card (Cyc p) = p ^ 3
  have h1 : Nat.card (Cyc (p ^ 2)) = p ^ 2 := by simp [Cyc]
  have h2 : Nat.card (Cyc p) = p := by simp [Cyc]
  rw [h1, h2]
  ring

theorem card_CpCubed : Nat.card (CpCubed p) = p ^ 3 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : Nat.card (Cyc p) = p := by simp [Cyc]
  rw [Nat.card_prod, Nat.card_prod, hp]
  ring

theorem card_M2 : Nat.card (M2 p) = p ^ 3 := by
  rw [Nat.card_congr (SemidirectProduct.equivProd (φ := actM2 p))]
  exact card_Cp2xCp p

theorem card_M1 : Nat.card (M1 p) = p ^ 3 := by
  rw [Nat.card_congr (SemidirectProduct.equivProd (φ := actM1 p))]
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : Nat.card (Cyc p) = p := by simp [Cyc]
  rw [Nat.card_prod, Nat.card_prod, hp]
  ring

end SkewBraces.OrderP3
