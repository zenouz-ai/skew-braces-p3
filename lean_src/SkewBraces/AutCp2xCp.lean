import SkewBraces.Sylow
import SkewBraces.Groups

/-!
# Automorphisms of `C_{p²} × C_p` (thesis Lemma L3)

Every automorphism of `N = C_{p²} × C_p` is given by a matrix `(l, r p; m, n)`
with `l ∈ (ℤ/p²)ˣ`, `n ∈ (ℤ/p)ˣ` and `r, m ∈ ℤ/p`. The Sylow `p`-subgroup of
`Aut N` consists of the matrices with `l ≡ 1 (mod p)` and `n = 1`; it is
normal of order `p³`.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

private instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
private instance : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩

/-- Reduction modulo `p`, `ℤ/p² → ℤ/p`. -/
def redP : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

/-- In `ℤ/p` with `p > 2`, `2` is not zero. -/
theorem two_ne_zero_zmod (hp : 2 < p) : (2 : ZMod p) ≠ 0 := fun h =>
  (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp h)).not_gt hp

/-- `p` divides `p.choose k` for `0 < k < p`. -/
theorem choose_p_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hkp : k < p) : (p.choose k : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : p.Prime).dvd_choose_self hk0 hkp)

/-- Multiplication by `p` as an injection `ℤ/p → ℤ/p²`. -/
def mulP : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft (p : ZMod (p ^ 2))).comp (Int.castAddHom _), by
    simp [← sq, ← Nat.cast_pow]⟩

private theorem mulP_natCast (k : ℕ) :
    mulP p (k : ZMod p) = (p : ZMod (p ^ 2)) * k := by
  rw [← Int.cast_natCast (R := ZMod p), mulP, ZMod.lift_coe]
  simp

private theorem mulP_val (c : ZMod p) : mulP p c = (p : ZMod (p ^ 2)) * c.val := by
  simpa only [ZMod.natCast_zmod_val] using mulP_natCast p c.val

private theorem redP_natCast_val (x : ZMod (p ^ 2)) : redP p x = (x.val : ZMod p) :=
  ZMod.cast_eq_val (R := ZMod p) x

/-- Multiplication by `p` depends only on the residue modulo `p`. -/
theorem mulP_redP (x : ZMod (p ^ 2)) : mulP p (redP p x) = p * x := by
  rw [redP_natCast_val, mulP_natCast, ZMod.natCast_zmod_val]

/-- Reduction modulo `p` kills the image of multiplication by `p`. -/
theorem redP_mulP (c : ZMod p) : redP p (mulP p c) = 0 := by
  simp [mulP_val]

/-- Multiplication by `p` is injective as a map `ℤ/p → ℤ/p²`. -/
theorem mulP_injective : Function.Injective (mulP p) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hdvd : p ^ 2 ∣ p * c.val := by
    rwa [mulP_val, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hc
  rw [sq, mul_dvd_mul_iff_left (Fact.out : p.Prime).ne_zero] at hdvd
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff c.val p).mpr hdvd

/-- Multiplication by `p` kills exactly the elements that reduce to zero modulo `p`. -/
theorem p_mul_eq_zero_iff (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ redP p x = 0 := by
  rw [← mulP_redP, ← (mulP p).map_zero]
  exact (mulP_injective p).eq_iff

/-- An element of `ℤ/p²` that reduces to zero modulo `p` is a multiple of `p`. -/
theorem exists_mulP_of_redP_eq_zero {x : ZMod (p ^ 2)} (hx : redP p x = 0) :
    ∃ r : ZMod p, mulP p r = x := by
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp (by rwa [redP_natCast_val] at hx)
  refine ⟨(x.val / p : ℕ), ?_⟩
  rw [mulP_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

/-- Multiplying `mulP p c` by `x` only depends on `x` modulo `p`. -/
theorem mulP_mul (c : ZMod p) (x : ZMod (p ^ 2)) :
    mulP p c * x = mulP p (c * redP p x) := by
  calc
    mulP p c * x = (c.val : ZMod (p ^ 2)) * (p * x) := by
      rw [mulP_val, mul_comm (p : ZMod (p ^ 2)), mul_assoc]
    _ = mulP p (c * redP p x) := by
      rw [← mulP_redP, ← nsmul_eq_mul, ← (mulP p).map_nsmul, nsmul_eq_mul,
        ZMod.natCast_zmod_val]

/-- An element modulo `p²` is a unit exactly when its reduction modulo `p` is nonzero. -/
theorem isUnit_iff_redP_ne_zero (x : ZMod (p ^ 2)) : IsUnit x ↔ redP p x ≠ 0 := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) two_pos,
    ne_eq, ZMod.natCast_eq_zero_iff]

/-- The standard generators `e₁ = (1, 0)` and `e₂ = (0, 1)` of `C_{p²} × C_p`. -/
private def e1 : Cp2xCp p := (ofAdd 1, 1)
private def e2 : Cp2xCp p := (1, ofAdd 1)

private theorem eq_e1_pow_mul_e2_pow (g : Cp2xCp p) :
    g = e1 p ^ (toAdd g.1).val * e2 p ^ (toAdd g.2).val := by
  apply Prod.ext
  · simp only [e1, e2, Prod.fst_mul, Prod.pow_fst, one_pow, mul_one]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · simp only [e1, e2, Prod.snd_mul, Prod.pow_snd, one_pow, one_mul]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- The `p`-th power of `(x, y)` in `C_{p²} × C_p` is `(p x, 0)`. -/
theorem cp2xCp_pow_p (g : Cp2xCp p) : g ^ p = (ofAdd (p * toAdd g.1), 1) := by
  apply Prod.ext
  · apply toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul]
  · apply toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul]

private theorem redP_toAdd_aut_e2 (α : MulAut (Cp2xCp p)) :
    redP p (toAdd (α (e2 p)).1) = 0 := by
  have he : e2 p ^ p = 1 := by
    rw [cp2xCp_pow_p]
    simp [e2]
  have h : α (e2 p) ^ p = 1 := by rw [← map_pow, he, map_one]
  rw [cp2xCp_pow_p] at h
  exact (p_mul_eq_zero_iff p _).mp (congrArg (fun g : Cp2xCp p => toAdd g.1) h)

/-- The underlying function of the matrix automorphism `(l, r p; m, n)`. -/
private def autMatFun (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ) :
    Cp2xCp p → Cp2xCp p :=
  fun g =>
    (ofAdd ((l : ZMod (p ^ 2)) * toAdd g.1 + mulP p (r * toAdd g.2)),
      ofAdd (m * redP p (toAdd g.1) + (n : ZMod p) * toAdd g.2))

private def autMatHom (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ) :
    Cp2xCp p →* Cp2xCp p where
  toFun := autMatFun p l r m n
  map_one' := by
    apply Prod.ext
    · simp [autMatFun]
    · simp [autMatFun]
  map_mul' g h := by
    apply Prod.ext
    · simp only [autMatFun, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add,
        mul_add, (mulP p).map_add]
      congr 1
      ring
    · simp only [autMatFun, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add,
        (redP p).map_add, mul_add]
      congr 1
      ring

private theorem autMatHom_injective (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ) :
    Function.Injective (autMatHom p l r m n) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : (l : ZMod (p ^ 2)) * toAdd g.1 + mulP p (r * toAdd g.2) = 0 := by
    simpa [autMatHom, autMatFun] using congrArg (fun z : Cp2xCp p => toAdd z.1) hg
  have h2 : m * redP p (toAdd g.1) + (n : ZMod p) * toAdd g.2 = 0 := by
    simpa [autMatHom, autMatFun] using congrArg (fun z : Cp2xCp p => toAdd z.2) hg
  have hx : redP p (toAdd g.1) = 0 := by
    have := congrArg (redP p) h1
    rw [map_add, map_mul, redP_mulP, add_zero, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left ((isUnit_iff_redP_ne_zero p _).mp l.isUnit)
  have hy : toAdd g.2 = 0 := by
    rw [hx, mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Units.ne_zero n)
  have hx0 : toAdd g.1 = 0 := by
    rw [hy, mul_zero, map_zero, add_zero] at h1
    exact l.mul_right_inj.mp (h1.trans (mul_zero _).symm)
  exact Prod.ext (toAdd_eq_zero.mp hx0) (toAdd_eq_zero.mp hy)

/-- The automorphism with matrix `(l, r p; m, n)` (Lemma `L3`). -/
noncomputable def autMat (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ) :
    MulAut (Cp2xCp p) :=
  MulEquiv.ofBijective (autMatHom p l r m n)
    (Finite.injective_iff_bijective.mp (autMatHom_injective p l r m n))

/-- Action of the matrix `(l, r p; m, n)` on `(x, y)`. -/
theorem autMat_apply (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ)
    (x : ZMod (p ^ 2)) (y : ZMod p) :
    autMat p l r m n (ofAdd x, ofAdd y) =
      (ofAdd (l * x + mulP p (r * y)),
        ofAdd (m * redP p x + n * y)) :=
  rfl

private theorem autMat_e1 (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ) :
    autMat p l r m n (e1 p) = (ofAdd (l : ZMod (p ^ 2)), ofAdd m) := by
  change autMat p l r m n (ofAdd 1, ofAdd 0) = _
  rw [autMat_apply]
  simp

private theorem autMat_e2 (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ) :
    autMat p l r m n (e2 p) = (ofAdd (mulP p r), ofAdd (n : ZMod p)) := by
  change autMat p l r m n (ofAdd 0, ofAdd 1) = _
  rw [autMat_apply]
  simp

private theorem redP_toAdd_aut_e1_ne_zero (α : MulAut (Cp2xCp p)) :
    redP p (toAdd (α (e1 p)).1) ≠ 0 := by
  intro hl
  have him : α (e1 p) ^ p = 1 := by
    rw [cp2xCp_pow_p, (p_mul_eq_zero_iff p _).mpr hl]
    rfl
  have he : e1 p ^ p = 1 := α.injective (by simpa only [map_pow, map_one] using him)
  rw [cp2xCp_pow_p] at he
  have hfirst : (p : ZMod (p ^ 2)) * 1 = 0 :=
    congrArg (fun g : Cp2xCp p => toAdd g.1) he
  have hred := (p_mul_eq_zero_iff p _).mp hfirst
  rw [map_one] at hred
  exact one_ne_zero hred

private theorem toAdd_aut_e2_snd_ne_zero (α : MulAut (Cp2xCp p)) :
    toAdd (α (e2 p)).2 ≠ 0 := by
  intro hn
  obtain ⟨x, hx⟩ := exists_mulP_of_redP_eq_zero p (redP_toAdd_aut_e2 p α)
  let v : Cp2xCp p := (ofAdd (x.val : ZMod (p ^ 2)), 1)
  have him : α (e2 p) = v ^ p := by
    rw [cp2xCp_pow_p]
    rw [mulP_val] at hx
    exact Prod.ext (congrArg ofAdd hx.symm) (toAdd_eq_zero.mp hn)
  have he : e2 p = (α.symm v) ^ p := by
    rw [← map_pow, ← him, MulEquiv.symm_apply_apply]
  rw [cp2xCp_pow_p] at he
  exact one_ne_zero (congrArg (fun g : Cp2xCp p => toAdd g.2) he)

private theorem exists_autMat (α : MulAut (Cp2xCp p)) :
    ∃ (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (n : (ZMod p)ˣ), α = autMat p l r m n := by
  obtain ⟨r, hr⟩ := exists_mulP_of_redP_eq_zero p (redP_toAdd_aut_e2 p α)
  have hl := (isUnit_iff_redP_ne_zero p _).mpr (redP_toAdd_aut_e1_ne_zero p α)
  have hn := isUnit_iff_ne_zero.mpr (toAdd_aut_e2_snd_ne_zero p α)
  let β := autMat p hl.unit r (toAdd (α (e1 p)).2) hn.unit
  have h1 : α (e1 p) = β (e1 p) := by
    rw [show β (e1 p) = _ from autMat_e1 .., IsUnit.unit_spec, ofAdd_toAdd, ofAdd_toAdd]
  have h2 : α (e2 p) = β (e2 p) := by
    rw [show β (e2 p) = _ from autMat_e2 .., hr, IsUnit.unit_spec, ofAdd_toAdd, ofAdd_toAdd]
  refine ⟨hl.unit, r, toAdd (α (e1 p)).2, hn.unit, MulEquiv.ext fun g => ?_⟩
  change α g = β g
  rw [eq_e1_pow_mul_e2_pow p g]
  simp only [map_mul, map_pow, h1, h2]

/-- Every automorphism of `C_{p²} × C_p` is uniquely a matrix `(l, r p; m, n)`. -/
theorem autMat_bijective : Function.Bijective
    (fun q : (ZMod (p ^ 2))ˣ × ZMod p × ZMod p × (ZMod p)ˣ =>
      autMat p q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  constructor
  · intro q q' h
    have h1 := congrArg (fun α : MulAut (Cp2xCp p) => α (e1 p)) h
    have h2 := congrArg (fun α : MulAut (Cp2xCp p) => α (e2 p)) h
    simp only [autMat_e1, autMat_e2] at h1 h2
    have hl : q.1 = q'.1 := Units.ext (ofAdd.injective (Prod.mk.inj h1).1)
    have hm : q.2.2.1 = q'.2.2.1 := ofAdd.injective (Prod.mk.inj h1).2
    have hr : q.2.1 = q'.2.1 := mulP_injective p (ofAdd.injective (Prod.mk.inj h2).1)
    have hn : q.2.2.2 = q'.2.2.2 := Units.ext (ofAdd.injective (Prod.mk.inj h2).2)
    exact Prod.ext hl (Prod.ext hr (Prod.ext hm hn))
  · intro α
    obtain ⟨l, r, m, n, h⟩ := exists_autMat p α
    exact ⟨(l, r, m, n), h.symm⟩

/-- `|Aut(C_{p²} × C_p)| = p³ (p - 1)²` (Lemma `L3`). -/
theorem card_mulAut_Cp2xCp : Nat.card (MulAut (Cp2xCp p)) = p ^ 3 * (p - 1) ^ 2 := by
  have hcard : Nat.card (MulAut (Cp2xCp p)) =
      Nat.card ((ZMod (p ^ 2))ˣ × ZMod p × ZMod p × (ZMod p)ˣ) :=
    (Nat.card_eq_of_bijective _ (autMat_bijective p)).symm
  rw [hcard, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := (ZMod (p ^ 2))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (Fact.out : p.Prime) two_pos, Nat.totient_prime (Fact.out : p.Prime)]
  ring

/-- The unit `1 + p A` in `(ℤ/p²ℤ)ˣ`. -/
private def oneAddMulP (A : ZMod p) : (ZMod (p ^ 2))ˣ :=
  Units.mkOfMulEqOne (1 + mulP p A) (1 - mulP p A) <| by
    have hsq : mulP p A * mulP p A = 0 := by
      rw [mulP_mul, redP_mulP, mul_zero, map_zero]
    calc
      (1 + mulP p A) * (1 - mulP p A) = 1 - mulP p A * mulP p A := by ring
      _ = 1 := by rw [hsq, sub_zero]

/-- The element `(A, B, C) = α₁^A α₂^B α₃^C` of `P`. -/
noncomputable def sylAut (A B C : ZMod p) : MulAut (Cp2xCp p) :=
  autMat p (oneAddMulP p A) C B 1

/-- Action of `(A, B, C)` on `(x, y)`, formula (2.1). -/
theorem sylAut_apply (A B C : ZMod p) (x : ZMod (p ^ 2)) (y : ZMod p) :
    sylAut p A B C (ofAdd x, ofAdd y) =
      (ofAdd (x + mulP p (A * redP p x + C * y)),
        ofAdd (y + B * redP p x)) := by
  simp only [sylAut, autMat_apply, oneAddMulP, Units.val_mkOfMulEqOne, Units.val_one,
    add_mul, one_mul, mulP_mul, (mulP p).map_add]
  rw [add_assoc, add_comm (B * redP p x) y]

/-- The parameters `(0, 0, 0)` give the identity automorphism. -/
theorem sylAut_zero : sylAut p 0 0 0 = 1 := by
  refine MulEquiv.ext fun g => ?_
  have hg : g = (ofAdd (toAdd g.1), ofAdd (toAdd g.2)) := by simp
  rw [hg, sylAut_apply]
  simp

/-- Product formula (2.2) for the Sylow parameters. -/
theorem sylAut_mul (A B C A' B' C' : ZMod p) :
    sylAut p A B C * sylAut p A' B' C' = sylAut p (A + A' + C * B') (B + B') (C + C') := by
  refine MulEquiv.ext fun g => ?_
  have hg : g = (ofAdd (toAdd g.1), ofAdd (toAdd g.2)) := by simp
  rw [hg, MulAut.mul_apply, sylAut_apply, sylAut_apply, sylAut_apply]
  simp only [map_add, redP_mulP, add_zero]
  apply Prod.ext
  · refine congrArg Multiplicative.ofAdd ?_
    simp only [mul_add, add_mul, (mulP p).map_add]
    ring_nf
  · refine congrArg Multiplicative.ofAdd ?_
    ring

/-- Distinct parameters give distinct Sylow elements. -/
theorem sylAut_injective : Function.Injective
    (fun q : ZMod p × ZMod p × ZMod p => sylAut p q.1 q.2.1 q.2.2) := by
  intro q q' h
  have hmat : (oneAddMulP p q.1, q.2.2, q.2.1, (1 : (ZMod p)ˣ)) =
      (oneAddMulP p q'.1, q'.2.2, q'.2.1, 1) := (autMat_bijective p).injective h
  simp only [Prod.mk.injEq] at hmat
  obtain ⟨hl, hC, hB, _⟩ := hmat
  have hA : 1 + mulP p q.1 = 1 + mulP p q'.1 := congrArg Units.val hl
  exact Prod.ext (mulP_injective p (add_left_cancel hA)) (Prod.ext hB hC)

/-- The homomorphism sending a matrix to its two diagonal entries modulo `p`. -/
private def autMod : MulAut (Cp2xCp p) →* ZMod p × ZMod p where
  toFun α := (redP p (toAdd (α (e1 p)).1), toAdd (α (e2 p)).2)
  map_one' := Prod.ext (by simp [e1]) rfl
  map_mul' α β := by
    obtain ⟨l, r, m, n, rfl⟩ := exists_autMat p α
    obtain ⟨l', r', m', n', rfl⟩ := exists_autMat p β
    apply Prod.ext
    · simp [MulAut.mul_apply, autMat_e1, autMat_apply, redP_mulP]
    · simp [MulAut.mul_apply, autMat_e2, autMat_apply, redP_mulP]

private theorem sylAut_mem_ker (A B C : ZMod p) : sylAut p A B C ∈ (autMod p).ker := by
  apply MonoidHom.mem_ker.mpr
  exact Prod.ext (by simp [autMod, sylAut, autMat_e1, oneAddMulP, redP_mulP])
    (by simp [autMod, sylAut, autMat_e2])

private theorem exists_sylAut_of_mem_ker {α : MulAut (Cp2xCp p)} (hα : α ∈ (autMod p).ker) :
    ∃ A B C, α = sylAut p A B C := by
  obtain ⟨l, r, m, n, rfl⟩ := exists_autMat p α
  have h := MonoidHom.mem_ker.mp hα
  have hl : redP p (l : ZMod (p ^ 2)) = 1 := by
    simpa [autMod, autMat_e1] using congrArg Prod.fst h
  have hn : n = 1 := Units.ext (by simpa [autMod, autMat_e2] using congrArg Prod.snd h)
  obtain ⟨A, hA⟩ := exists_mulP_of_redP_eq_zero p
    (show redP p ((l : ZMod (p ^ 2)) - 1) = 0 by simp [hl])
  have hL : l = oneAddMulP p A := Units.ext (by simp [oneAddMulP, hA])
  exact ⟨A, m, r, by rw [hL, hn, sylAut]⟩

private theorem card_ker_autMod : Nat.card (autMod p).ker = p ^ 3 := by
  let f : ZMod p × ZMod p × ZMod p → (autMod p).ker := fun q =>
    ⟨sylAut p q.1 q.2.1 q.2.2, sylAut_mem_ker p q.1 q.2.1 q.2.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' h
      exact sylAut_injective p (Subtype.ext_iff.mp h)
    · intro ⟨α, hα⟩
      obtain ⟨A, B, C, h⟩ := exists_sylAut_of_mem_ker p hα
      exact ⟨(A, B, C), Subtype.ext h.symm⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

/-- The Sylow `p`-subgroup of `Aut(C_{p²} × C_p)`, equal to the kernel of reduction of `(l, n)`. -/
noncomputable def sylowAutCp2xCp : Sylow p (MulAut (Cp2xCp p)) :=
  Sylow.ofCard (autMod p).ker <| by
    have hprime : p.Prime := Fact.out
    have hnotdvd : ¬ p ∣ (p - 1) ^ 2 := by
      intro hdvd
      have hp1 : p ∣ p - 1 := hprime.dvd_of_dvd_pow hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hprime.one_lt) hp1
      exact (Nat.not_le_of_gt (Nat.sub_lt hprime.pos Nat.one_pos)) hle
    have hfac : (p ^ 3 * (p - 1) ^ 2).factorization p = 3 := by
      have hp1 : (p - 1) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Nat.sub_ne_zero_of_lt hprime.one_lt)
      rw [Nat.factorization_mul (pow_ne_zero 3 hprime.ne_zero) hp1, add_apply,
        Nat.factorization_pow_self hprime, Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
    rw [card_ker_autMod, card_mulAut_Cp2xCp, hfac]

/-- Membership in the Sylow subgroup is equivalent to being some `sylAut A B C`. -/
theorem mem_sylowAutCp2xCp (α : MulAut (Cp2xCp p)) :
    α ∈ (sylowAutCp2xCp p).toSubgroup ↔ ∃ A B C, α = sylAut p A B C := by
  change α ∈ (autMod p).ker ↔ _
  constructor
  · exact exists_sylAut_of_mem_ker p
  · rintro ⟨A, B, C, rfl⟩
    exact sylAut_mem_ker p A B C

/-- The Sylow `p`-subgroup of `Aut(C_{p²} × C_p)` is normal. -/
theorem sylowAutCp2xCp_normal : (sylowAutCp2xCp p).toSubgroup.Normal :=
  inferInstanceAs ((autMod p).ker.Normal)

/-- `C_{p²} × C_p` is a `p`-group. -/
theorem isPGroup_Cp2xCp : IsPGroup p (Cp2xCp p) := by
  rw [IsPGroup.iff_card, card_Cp2xCp]
  exact ⟨3, rfl⟩

/-- Regular subgroups of `Hol(C_{p²} × C_p)` have right components in the Sylow subgroup. -/
theorem exists_right_eq_sylAut {H : Subgroup (Hol (Cp2xCp p))} (hreg : IsRegular H)
    {h : Hol (Cp2xCp p)} (hh : h ∈ H) : ∃ A B C, h.right = sylAut p A B C := by
  have hle := le_holSubgroup_of_normal (isPGroup_Cp2xCp p) (sylowAutCp2xCp p)
    (sylowAutCp2xCp_normal p) hreg
  exact (mem_sylowAutCp2xCp p h.right).mp (mem_holSubgroup.mp (hle hh))

end SkewBraces.OrderP3
