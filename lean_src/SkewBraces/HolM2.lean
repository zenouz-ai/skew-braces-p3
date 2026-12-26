import SkewBraces.Transport
import SkewBraces.AutCp2xCp
import SkewBraces.Recognition

set_option linter.style.header false

/-!
# Transport of regular subgroups from M₂

Baer coordinates identify the regular subgroups and describe their automorphism conjugacy.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

private abbrev m2Coords (X : ZMod (p ^ 2)) (y : ZMod p) : M2 p :=
  ⟨ofAdd X, ofAdd y⟩

private theorem m2Coords_mul (X X' : ZMod (p ^ 2)) (y y' : ZMod p) :
    m2Coords p X y * m2Coords p X' y' =
      m2Coords p (X + X' + mulP p (y * redP p X')) (y + y') := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left]
    change ofAdd X * ((powOnePlusP p) ^ y.val) (ofAdd X') = _
    rw [powOnePlusP_pow]
    apply congrArg ofAdd
    have h : mulP p y = (p : ZMod (p ^ 2)) * (y.val : ZMod (p ^ 2)) := by
      rw [← mulP_redP, map_natCast, ZMod.natCast_zmod_val]
    rw [← mulP_mul, h]
    simp only [toAdd_ofAdd]
    ring
  · rfl

private noncomputable def baerCoords : M2 p ≃ Cp2xCp p where
  toFun u := (ofAdd (toAdd u.left - mulP p (redP p (toAdd u.left) * toAdd u.right / 2)), u.right)
  invFun w := ⟨ofAdd (toAdd w.1 + mulP p (redP p (toAdd w.1) * toAdd w.2 / 2)), w.2⟩
  left_inv u := by
    apply SemidirectProduct.ext
    · apply toAdd.injective
      simp [redP_mulP]
    · rfl
  right_inv w := by
    apply Prod.ext
    · apply toAdd.injective
      simp [redP_mulP]
    · rfl

-- The central term in the multiplication in Baer coordinates.
private def correction (w z : Cp2xCp p) : Cp2xCp p :=
  (ofAdd (mulP p ((toAdd w.2 * redP p (toAdd z.1) - redP p (toAdd w.1) * toAdd z.2) / 2)), 1)

private theorem baerCoords_mul (hp : 2 < p) (u v : M2 p) :
    baerCoords p (u * v) =
      baerCoords p u * baerCoords p v * correction p (baerCoords p u) (baerCoords p v) := by
  obtain ⟨X, y⟩ := u
  obtain ⟨X', y'⟩ := v
  change baerCoords p (m2Coords p (toAdd X) (toAdd y) * m2Coords p (toAdd X') (toAdd y')) = _
  rw [m2Coords_mul]
  apply Prod.ext
  · apply toAdd.injective
    simp only [baerCoords, correction, Equiv.coe_fn_mk, toAdd_ofAdd, Prod.fst_mul,
      toAdd_mul, map_add, map_sub, redP_mulP, add_zero]
    rw [add_sub_assoc, ← map_sub]
    have h :
        toAdd y * redP p (toAdd X') -
            (redP p (toAdd X) + redP p (toAdd X')) * (toAdd y + toAdd y') / 2 =
          - (redP p (toAdd X) * toAdd y / 2) - redP p (toAdd X') * toAdd y' / 2 +
            (toAdd y * redP p (toAdd X') - redP p (toAdd X) * toAdd y') / 2 := by
      field_simp [two_ne_zero_zmod p hp]
      ring
    rw [h, map_add, map_sub, map_neg]
    abel_nf
  · exact (mul_one _).symm

private noncomputable def baerAction (u : M2 p) : MulAut (Cp2xCp p) :=
  sylAut p (toAdd u.right / 2) 0 (-redP p (toAdd u.left) / 2)

private theorem baerAction_apply (u v : M2 p) :
    baerAction p u (baerCoords p v) =
      baerCoords p v * correction p (baerCoords p u) (baerCoords p v) := by
  change sylAut p (toAdd u.right / 2) 0 (-redP p (toAdd u.left) / 2)
    (ofAdd (toAdd v.left - mulP p (redP p (toAdd v.left) * toAdd v.right / 2)),
      ofAdd (toAdd v.right)) = _
  rw [sylAut_apply]
  simp only [baerCoords, correction, Equiv.coe_fn_mk, toAdd_ofAdd, map_sub, redP_mulP,
    sub_zero, zero_mul, add_zero, Prod.mk_mul_mk, ← ofAdd_add, mul_one]
  congr 3
  ring_nf

-- The kernel consists of matrices with lower-right entry one.
private noncomputable def lastEntry : MulAut (Cp2xCp p) →* ZMod p where
  toFun β := toAdd (β (ofAdd 0, ofAdd 1)).2
  map_one' := rfl
  map_mul' β γ := by
    obtain ⟨⟨l, r, m, n⟩, rfl⟩ := (autMat_bijective p).surjective β
    obtain ⟨⟨l', r', m', n'⟩, rfl⟩ := (autMat_bijective p).surjective γ
    rw [MulAut.mul_apply, autMat_apply, autMat_apply, autMat_apply]
    simp [redP_mulP]

private theorem mem_lastEntry_ker (β : MulAut (Cp2xCp p)) :
    β ∈ (lastEntry p).ker ↔ ∃ l r m, β = autMat p l r m 1 := by
  constructor
  · intro h
    obtain ⟨⟨l, r, m, n⟩, rfl⟩ := (autMat_bijective p).surjective β
    have hn : n = 1 := Units.ext (by
      have hn := MonoidHom.mem_ker.mp h
      change toAdd (autMat p l r m n (ofAdd 0, ofAdd 1)).2 = 1 at hn
      rw [autMat_apply] at hn
      simpa using hn)
    exact ⟨l, r, m, by rw [hn]⟩
  · rintro ⟨l, r, m, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change toAdd (autMat p l r m 1 (ofAdd 0, ofAdd 1)).2 = 1
    rw [autMat_apply]
    simp

private theorem sylAut_mem_lastEntry_ker (a b c : ZMod p) :
    sylAut p a b c ∈ (lastEntry p).ker :=
  (mem_lastEntry_ker p _).mpr ⟨_, c, b, rfl⟩

private theorem card_lastEntry_ker : Nat.card (lastEntry p).ker = p ^ 3 * (p - 1) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let f (q : (ZMod (p ^ 2))ˣ × ZMod p × ZMod p) : (lastEntry p).ker :=
    ⟨autMat p q.1 q.2.1 q.2.2 1, (mem_lastEntry_ker p _).mpr ⟨_, _, _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q q' h
      have hmat : (q.1, q.2.1, q.2.2, (1 : (ZMod p)ˣ)) = (q'.1, q'.2.1, q'.2.2, 1) :=
        (autMat_bijective p).injective (Subtype.ext_iff.mp h)
      exact congrArg (fun t => (t.1, t.2.1, t.2.2.1)) hmat
    · intro ⟨β, hβ⟩
      obtain ⟨l, r, m, rfl⟩ := (mem_lastEntry_ker p β).mp hβ
      exact ⟨(l, r, m), rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := (ZMod (p ^ 2))ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (Fact.out : p.Prime) two_pos]
  ring

private theorem autMat_correction (l : (ZMod (p ^ 2))ˣ) (r m : ZMod p) (w z : Cp2xCp p) :
    autMat p l r m 1 (correction p w z) =
      correction p (autMat p l r m 1 w) (autMat p l r m 1 z) := by
  obtain ⟨X, y⟩ := w
  obtain ⟨X', y'⟩ := z
  change autMat p l r m 1 (correction p (X, y) (X', y')) =
    correction p (autMat p l r m 1 (ofAdd (toAdd X), ofAdd (toAdd y)))
      (autMat p l r m 1 (ofAdd (toAdd X'), ofAdd (toAdd y')))
  rw [autMat_apply, autMat_apply]
  simp only [correction, toAdd_ofAdd, ← ofAdd_zero, autMat_apply,
    Units.val_one, mul_zero, map_zero, add_zero, redP_mulP, map_add, map_mul, one_mul]
  rw [mul_comm (↑l : ZMod (p ^ 2)), mulP_mul]
  congr 3
  ring

private noncomputable def liftAut (hp : 2 < p) (β : (lastEntry p).ker) : MulAut (M2 p) where
  toEquiv := ((baerCoords p).trans β.val.toEquiv).trans (baerCoords p).symm
  map_mul' u v := by
    change (baerCoords p).symm (β.val (baerCoords p (u * v))) =
      (baerCoords p).symm (β.val (baerCoords p u)) * (baerCoords p).symm (β.val (baerCoords p v))
    apply (baerCoords p).injective
    rw [Equiv.apply_symm_apply, baerCoords_mul p hp, baerCoords_mul p hp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, map_mul]
    obtain ⟨l, r, m, hβ⟩ := (mem_lastEntry_ker p β.val).mp β.property
    rw [hβ, autMat_correction]

private theorem baerCoords_liftAut (hp : 2 < p) (β : (lastEntry p).ker) (u : M2 p) :
    baerCoords p (liftAut p hp β u) = β.val (baerCoords p u) :=
  (baerCoords p).apply_symm_apply _

-- Conjugation by the coordinate bijection gives an injection between groups of equal order.
private noncomputable def liftAutEquiv (hp : 2 < p) : (lastEntry p).ker ≃* MulAut (M2 p) := by
  let f : (lastEntry p).ker →* MulAut (M2 p) :=
    { toFun := liftAut p hp
      map_one' := by
        apply MulEquiv.ext
        intro u
        exact (baerCoords p).symm_apply_apply u
      map_mul' := by
        intro β γ
        apply MulEquiv.ext
        intro u
        apply (baerCoords p).injective
        simp only [MulAut.mul_apply, baerCoords_liftAut, Subgroup.coe_mul] }
  refine MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro β γ h
    apply Subtype.ext
    apply MulEquiv.ext
    intro w
    obtain ⟨u, rfl⟩ := (baerCoords p).surjective w
    have h' : liftAut p hp β u = liftAut p hp γ u := DFunLike.congr_fun h u
    rw [← baerCoords_liftAut p hp β, ← baerCoords_liftAut p hp γ, h']
  · rw [card_lastEntry_ker, card_mulAut_M2 p hp]

/-- Node 8, Steps 1–4: Baer transport matches regular subgroups and their automorphism conjugacy. -/
theorem exists_regSub_M2_equiv (hp : 2 < p) (G : Type*) [Group G] [Finite G] :
    ∃ e : RegSub G (M2 p) ≃ RegSub G (Cp2xCp p),
      ∀ H K, AutConj (M2 p) H.val K.val ↔
        ∃ l r m, (e K).val = (e H).val.map (autConjHom (autMat p l r m 1)) := by
  have hmul (u v : M2 p) :
      baerCoords p (u * v) = baerCoords p u * baerAction p u (baerCoords p v) := by
    rw [baerAction_apply, baerCoords_mul p hp, mul_assoc]
  obtain ⟨e, he⟩ := exists_regSubTransport (baerCoords p) (baerAction p) (lastEntry p).ker
    (liftAutEquiv p hp) hmul (baerCoords_liftAut p hp)
    (fun u => sylAut_mem_lastEntry_ker p ..) G
  have hle (H : RegSub G (Cp2xCp p)) : H.val ≤ holSubgroup (lastEntry p).ker := by
    intro h hh
    obtain ⟨a, b, c, hr⟩ := exists_right_eq_sylAut p H.property.1 hh
    exact mem_holSubgroup.mpr (hr ▸ sylAut_mem_lastEntry_ker p a b c)
  refine ⟨e.trans (Equiv.subtypeUnivEquiv hle), fun H K => (he H K).trans ?_⟩
  constructor
  · rintro ⟨β, hβ, h⟩
    obtain ⟨l, r, m, rfl⟩ := (mem_lastEntry_ker p β).mp hβ
    exact ⟨l, r, m, h⟩
  · rintro ⟨l, r, m, h⟩
    exact ⟨_, (mem_lastEntry_ker p _).mpr ⟨l, r, m, rfl⟩, h⟩

end SkewBraces.OrderP3
