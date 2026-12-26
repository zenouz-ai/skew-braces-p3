import SkewBraces.FamilyHeis
import SkewBraces.RecognitionM1

set_option linter.style.header false

/-!
# Isomorphism types of regular subgroups of `Hol(C_p³)`

For `p > 3`, every element of `C_p³ ⋊ P` has order dividing `p` (Step 8), so every regular
subgroup of `Hol(C_p³)` has exponent `p` and is isomorphic to `C_p³` or `M₁` according to
whether it is abelian (Step 9). We determine the isomorphism type of every subgroup in
Families I and II of Theorem S.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

/-- Formula for the `n`-th power of an element of `C_p³ ⋊ P`. -/
theorem hol_triAut_pow (z x y A B C : ZMod p) (n : ℕ) :
    (⟨pt p z x y, triAut p A B C⟩ : Hol (CpCubed p)) ^ n =
      ⟨pt p
        ((n : ZMod p) * z + (n.choose 2 : ZMod p) * (A * x + C * y) +
          (n.choose 3 : ZMod p) * C * B * x)
        ((n : ZMod p) * x)
        ((n : ZMod p) * y + (n.choose 2 : ZMod p) * B * x),
       triAut p ((n : ZMod p) * A + (n.choose 2 : ZMod p) * C * B)
        ((n : ZMod p) * B) ((n : ZMod p) * C)⟩ := by
  induction n with
  | zero =>
    apply SemidirectProduct.ext
    · simp only [pow_zero, SemidirectProduct.one_left, Nat.choose_zero_succ, Nat.cast_zero,
        zero_mul, add_zero]
      rfl
    · simp only [pow_zero, SemidirectProduct.one_right, Nat.choose_zero_succ, Nat.cast_zero,
        zero_mul, add_zero, triAut_zero]
  | succ n ih =>
    rw [pow_succ, ih]
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, MonoidHom.id_apply, triAut_apply, pt_mul, pt_inj,
        Nat.choose_succ_succ, Nat.choose_one_right]
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring
    · simp only [SemidirectProduct.mul_right, triAut_mul, triAut_inj,
        Nat.choose_succ_succ, Nat.choose_one_right]
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- Step 8 (Thesis E101): for `p > 3`, every element of `C_p³ ⋊ P` has order dividing `p`. -/
theorem hol_pow_prime_eq_one (hp : 3 < p) (u : CpCubed p) (A B C : ZMod p) :
    (⟨u, triAut p A B C⟩ : Hol (CpCubed p)) ^ p = 1 := by
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  rw [hol_triAut_pow]
  have h2 := choose_p_eq_zero p (by decide : 2 ≠ 0) (by omega : 2 < p)
  have h3 := choose_p_eq_zero p (by decide : 3 ≠ 0) hp
  apply SemidirectProduct.ext
  · simp only [ZMod.natCast_self, h2, h3, zero_mul, add_zero]
    rfl
  · simp only [ZMod.natCast_self, h2, zero_mul, add_zero]
    exact triAut_zero p

private theorem iso_of_isRegular (hp : 3 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) :
    ((∀ a b : H, a * b = b * a) → Nonempty (H ≃* CpCubed p)) ∧
    ((¬ ∀ a b : H, a * b = b * a) → Nonempty (H ≃* M1 p)) := by
  have hcard : Nat.card H = p ^ 3 := (card_eq_of_isRegular hH).trans (card_CpCubed p)
  have hexp : ∀ g : H, g ^ p = 1 := by
    obtain ⟨H', -, ⟨α, rfl⟩, huni⟩ := exists_autConj_right_eq_uniMat p hH
    intro g
    obtain ⟨a, b, c, hα⟩ := huni (autConjHom α g.val) (Subgroup.mem_map_of_mem _ g.property)
    have hpow : (autConjHom α g.val) ^ p = 1 := by
      have heq : autConjHom α g.val = ⟨(autConjHom α g.val).left, triAut p b c a⟩ :=
        SemidirectProduct.ext rfl hα
      rw [heq]
      exact hol_pow_prime_eq_one p hp _ b c a
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact autConjHom_injective α (by rw [map_pow, map_one, hpow])
  exact ⟨fun hcomm => nonempty_mulEquiv_CpCubed p hcard hcomm hexp,
    fun hnc => nonempty_mulEquiv_M1_of_exponent p hcard hnc hexp⟩

/-- Step 9: for `p > 3`, every regular subgroup of `Hol(C_p³)` is isomorphic to `C_p³` or `M₁`. -/
theorem mulEquiv_CpCubed_or_M1_of_isRegular (hp : 3 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) : Nonempty (H ≃* CpCubed p) ∨ Nonempty (H ≃* M1 p) := by
  obtain ⟨hC, hM⟩ := iso_of_isRegular p hp hH
  by_cases hc : ∀ a b : H, a * b = b * a
  · exact Or.inl (hC hc)
  · exact Or.inr (hM hc)

/-- Step 9: a Family I subgroup with `c = s` is isomorphic to `C_p³`. -/
theorem famOne_iso_CpCubed (hp : 3 < p) (q : Cp2xCpParam p)
    (hq : q.val.2.2.1 = q.val.2.2.2.1) :
    Nonempty (famOne p (Nat.lt_of_succ_lt hp) q ≃* CpCubed p) := by
  have hreg := famOne_isRegular p (Nat.lt_of_succ_lt hp) q
  refine (iso_of_isRegular p hp hreg).1 fun g₁ g₂ => ?_
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change c = s at hq
  subst hq
  rcases g₁ with ⟨⟨u₁, α₁⟩, h₁⟩
  rcases g₂ with ⟨⟨u₂, α₂⟩, h₂⟩
  obtain ⟨z₁, x₁, y₁, rfl⟩ := exists_eq_pt p u₁
  obtain ⟨z₂, x₂, y₂, rfl⟩ := exists_eq_pt p u₂
  obtain rfl := (mem_famOne p (Nat.lt_of_succ_lt hp) _ z₁ x₁ y₁ α₁).mp h₁
  obtain rfl := (mem_famOne p (Nat.lt_of_succ_lt hp) _ z₂ x₂ y₂ α₂).mp h₂
  apply ((isRegular_iff_bijective _).mp hreg).1
  simp only [holAct, map_one, mul_one, Subgroup.coe_mul, SemidirectProduct.mul_left,
    MonoidHom.id_apply, triAut_apply, pt_mul, pt_inj, lamOne, sub_self, mul_zero, zero_mul,
    add_zero]
  exact ⟨by ring, by ring, by ring⟩

/-- Step 9: a Family I subgroup with `c ≠ s` is isomorphic to `M₁`. -/
theorem famOne_iso_M1 (hp : 3 < p) (q : Cp2xCpParam p)
    (hq : q.val.2.2.1 ≠ q.val.2.2.2.1) :
    Nonempty (famOne p (Nat.lt_of_succ_lt hp) q ≃* M1 p) := by
  have hlt := Nat.lt_of_succ_lt hp
  refine (iso_of_isRegular p hp (famOne_isRegular p hlt q)).2 fun hc => ?_
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  let q' : Cp2xCpParam p := ⟨(a, b, c, s, t), hbt⟩
  let gσ : famOne p hlt q' :=
    ⟨⟨pt p 0 1 0, triAut p (lamOne p q' 1 0).1 (lamOne p q' 1 0).2.1 (lamOne p q' 1 0).2.2⟩,
      (mem_famOne p hlt q' 0 1 0 _).mpr rfl⟩
  let gτ : famOne p hlt q' :=
    ⟨⟨pt p 0 0 1, triAut p (lamOne p q' 0 1).1 (lamOne p q' 0 1).2.1 (lamOne p q' 0 1).2.2⟩,
      (mem_famOne p hlt q' 0 0 1 _).mpr rfl⟩
  have hleft := congrArg (fun g : famOne p hlt q' => g.val.left) (hc gσ gτ)
  simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, MonoidHom.id_apply, gσ, gτ,
    triAut_apply, pt_mul, pt_inj, lamOne, q', mul_one, mul_zero, zero_mul, sub_self, zero_div,
    zero_add, add_zero] at hleft
  exact hq hleft.1

/-- Step 9: every Family II subgroup is isomorphic to `M₁`. -/
theorem famTwo_iso_M1 (hp : 3 < p) (k : (ZMod p)ˣ) (r q w : ZMod p) :
    Nonempty (famTwo p (Nat.lt_of_succ_lt hp) k r q w ≃* M1 p) := by
  have hlt := Nat.lt_of_succ_lt hp
  refine (iso_of_isRegular p hp (famTwo_isRegular p hlt k r q w)).2 fun hc => ?_
  let mρ := lamTwo p k r q w 1 0 0
  let mσ := lamTwo p k r q w 0 1 0
  let gρ : famTwo p hlt k r q w :=
    ⟨⟨pt p 1 0 0, triAut p (w * 0 + r * mρ) mρ 0⟩, (mem_famTwo p hlt k r q w 1 0 0 _).mpr rfl⟩
  let gσ : famTwo p hlt k r q w :=
    ⟨⟨pt p 0 1 0, triAut p (w * 1 + r * mσ) mσ 0⟩, (mem_famTwo p hlt k r q w 0 1 0 _).mpr rfl⟩
  have hleft := congrArg (fun g : famTwo p hlt k r q w => g.val.left) (hc gρ gσ)
  simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, MonoidHom.id_apply, gρ, gσ,
    triAut_apply, pt_mul, pt_inj, mρ, lamTwo, mul_zero, zero_mul, zero_div, sub_zero, zero_add,
    add_zero, mul_one, one_div] at hleft
  exact inv_ne_zero (Units.ne_zero k) hleft.2.2

end SkewBraces.OrderP3
