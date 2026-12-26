import SkewBraces.FamilyHeis
import SkewBraces.RecognitionM1

set_option linter.style.header false

/-! Every regular subgroup with unitriangular parts belongs to one of the two families. -/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private noncomputable abbrev aff (z x y A B C : ZMod p) : Hol (CpCubed p) :=
  ⟨pt p z x y, triAut p A B C⟩

private theorem aff_mul (z x y A B C z' x' y' A' B' C' : ZMod p) :
    aff p z x y A B C * aff p z' x' y' A' B' C' =
      aff p (z + (z' + A * x' + C * y')) (x + x') (y + (y' + B * x'))
        (A + A' + C * B') (B + B') (C + C') := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, MonoidHom.id_apply, triAut_apply, pt_mul]
  · exact triAut_mul p A B C A' B' C'

private theorem aff_eq {z x y A B C z' x' y' A' B' C' : ZMod p} :
    aff p z x y A B C = aff p z' x' y' A' B' C' ↔
      (z = z' ∧ x = x' ∧ y = y') ∧ (A = A' ∧ B = B' ∧ C = C') := by
  exact ⟨fun h => ⟨(pt_inj p).mp (congrArg SemidirectProduct.left h),
    (triAut_inj p).mp (congrArg SemidirectProduct.right h)⟩,
    fun h => SemidirectProduct.ext ((pt_inj p).mpr h.1) ((triAut_inj p).mpr h.2)⟩

private theorem aff_pow_x_zero (hp : 2 < p) (z y A B C : ZMod p) (n : ℕ) :
    aff p z 0 y A B C ^ n =
      aff p (n * z + C * y * (n * (n - 1) / 2)) 0 (n * y)
        (n * A + C * B * (n * (n - 1) / 2)) (n * B) (n * C) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
    exact SemidirectProduct.ext rfl (triAut_zero p).symm
  | succ n ih =>
    rw [pow_succ, ih, aff_mul, aff_eq]
    simp only [Nat.cast_succ, mul_zero, add_zero, true_and]
    have h : ((n : ZMod p) + 1) * ((n : ZMod p) + 1 - 1) / 2 =
        n * (n - 1) / 2 + n := by
      field_simp [two_ne_zero_zmod p hp]
      ring
    rw [h]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring, by ring⟩

variable {H : Subgroup (Hol (CpCubed p))}

private theorem exists_aff
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C) {h : Hol (CpCubed p)} (hh : h ∈ H) :
    ∃ z x y A B C, h = aff p z x y A B C := by
  obtain ⟨z, x, y, hl⟩ := exists_eq_pt p h.left
  obtain ⟨A, B, C, hr⟩ := hP h hh
  exact ⟨z, x, y, A, B, C, SemidirectProduct.ext hl hr⟩

private theorem aff_at (hH : IsRegular H)
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C) (z x y : ZMod p) :
    ∃ A B C, aff p z x y A B C ∈ H := by
  obtain ⟨h, hh⟩ := (isRegular_iff_bijective H).mp hH |>.surjective (pt p z x y)
  obtain ⟨A, B, C, hr⟩ := hP h h.property
  have hl : h.val.left = pt p z x y := by simpa [holAct] using hh
  exact ⟨A, B, C, (SemidirectProduct.ext hl hr : h.val = aff p z x y A B C) ▸ h.property⟩

private theorem eq_of_left (hH : IsRegular H) {u v : Hol (CpCubed p)}
    (hu : u ∈ H) (hv : v ∈ H) (he : u.left = v.left) : u = v := by
  exact congrArg Subtype.val (((isRegular_iff_bijective H).mp hH).injective
    (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (by simpa [holAct] using he))

private def xHom (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C) :
    H →* Multiplicative (ZMod p) where
  toFun h := h.val.left.2.2
  map_one' := rfl
  map_mul' u v := by
    obtain ⟨z, x, y, A, B, C, hu⟩ := exists_aff p hP u.property
    obtain ⟨z', x', y', A', B', C', hv⟩ := exists_aff p hP v.property
    change ((u.val * v.val).left.2.2) = u.val.left.2.2 * v.val.left.2.2
    rw [hu, hv, aff_mul]
    rfl

private theorem rho_third (hH : IsRegular H)
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C)
    {a b c s d t : ZMod p} (hρ : aff p 1 0 0 a b c ∈ H) (hτ : aff p 0 0 1 s d t ∈ H) :
    c = 0 := by
  let f := xHom p hP
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨A, B, C, hx⟩ := aff_at p hH hP 0 (toAdd x) 0
    exact ⟨⟨_, hx⟩, rfl⟩
  have hr : Nat.card f.range = p := by
    rw [MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hc := Subgroup.card_ker_mul_card_range f
  rw [hr, card_eq_of_isRegular hH, card_CpCubed, pow_succ] at hc
  have hcard := Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hc
  have hcomm := isMulCommutative_iff.mp (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard)
  have he := congrArg (fun u : f.ker => u.val.val)
    (hcomm ⟨⟨_, hρ⟩, rfl⟩ ⟨⟨_, hτ⟩, rfl⟩)
  change aff p 1 0 0 a b c * aff p 0 0 1 s d t =
    aff p 0 0 1 s d t * aff p 1 0 0 a b c at he
  rw [aff_mul, aff_mul, aff_eq] at he
  have hz : 1 + c = 1 := by simpa using he.1.1
  exact add_left_cancel (hz.trans (add_zero _).symm)

private theorem rho_multiple_mem (hp : 2 < p) {a b c : ZMod p} (ha : aff p c 0 0 a b 0 ∈ H)
    (m : ZMod p) : aff p (m * c) 0 0 (m * a) (m * b) 0 ∈ H := by
  have h := H.pow_mem ha m.val
  rw [aff_pow_x_zero p hp, ZMod.natCast_zmod_val] at h
  simpa only [zero_mul, add_zero, mul_zero] using h

private theorem eq_of_generators (hp : 2 < p) {K : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hK : IsRegular K)
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C)
    {κ a b r s d t q w e f : ZMod p} (hκ : κ ≠ 0)
    (hk : aff p κ 0 0 a b 0 ∈ H ⊓ K) (ht : aff p r 0 1 s d t ∈ H ⊓ K)
    (hg : aff p q 1 0 w e f ∈ H ⊓ K) : H = K := by
  refine Subgroup.eq_of_le_of_card_ge ?_ (le_of_eq ?_)
  · intro u hu
    obtain ⟨z, x, y, A, B, C, hl⟩ := exists_aff p hP hu
    let g : H := ⟨_, hg.1⟩
    have hgp := (H ⊓ K).pow_mem hg x.val
    obtain ⟨z', x', y', A', B', C', h₁⟩ := exists_aff p hP hgp.1
    have hx : x' = x := by
      have hm := congrArg toAdd ((xHom p hP).map_pow g x.val)
      change toAdd ((xHom p hP) (g ^ x.val)) = toAdd (ofAdd (1 : ZMod p) ^ x.val) at hm
      change toAdd ((g.val ^ x.val).left.2.2) = _ at hm
      rw [show g.val ^ x.val = aff p z' x' y' A' B' C' from h₁] at hm
      change x' = _ at hm
      simpa [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val] using hm
    subst x'
    -- Right multiplication by powers of the other two elements sets y, then z.
    let l := y - y'
    let v := z' + (l * r + t * (l * (l - 1) / 2) + C' * l)
    let m := (z - v) / κ
    have hm : v + m * κ = z := by simp [m, div_mul_cancel₀ _ hκ]
    have h₂ := (H ⊓ K).mul_mem hgp ((H ⊓ K).pow_mem ht l.val)
    rw [h₁, aff_pow_x_zero p hp, ZMod.natCast_zmod_val, aff_mul] at h₂
    simp only [mul_zero, mul_one, add_zero] at h₂
    change aff p v x (y' + l) _ _ _ ∈ H ⊓ K at h₂
    have h₃ := (H ⊓ K).mul_mem h₂ (rho_multiple_mem p hp hk m)
    rw [aff_mul] at h₃
    simp only [mul_zero, add_zero, hm, show y' + l = y by simp [l]] at h₃
    exact (eq_of_left p hH hu h₃.1 (by rw [hl])) ▸ h₃.2
  · rw [card_eq_of_isRegular hK, card_eq_of_isRegular hH]

private theorem family_one (hp : 2 < p) (hH : IsRegular H)
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C)
    {a b c s d t : ZMod p} (hρ : aff p 1 0 0 0 0 0 ∈ H)
    (hg : aff p 0 1 0 a b c ∈ H) (ht : aff p 0 0 1 s d t ∈ H) :
    ∃ q, H = famOne p hp q := by
  have shift (z : ZMod p) : aff p z 0 0 0 0 0 ∈ H := by
    simpa using rho_multiple_mem p hp hρ z
  -- Translation along ρ makes the entries depend only on x and y.
  have entries {z z' x y A B C A' B' C' : ZMod p}
      (hu : aff p z x y A B C ∈ H) (hv : aff p z' x y A' B' C' ∈ H) :
      A = A' ∧ B = B' ∧ C = C' := by
    have hs := H.mul_mem (shift (z - z')) hv
    rw [aff_mul] at hs
    simp only [zero_mul, add_zero, zero_add, sub_add_cancel] at hs
    exact (aff_eq p |>.mp (eq_of_left p hH hu hs rfl)).2
  have hd : d = 0 := by
    let l := 1 + d
    have h₁ := H.mul_mem ht hg
    have h₂ := H.mul_mem hg (H.pow_mem ht l.val)
    rw [aff_mul] at h₁
    rw [aff_pow_x_zero p hp, ZMod.natCast_zmod_val, aff_mul] at h₂
    simp only [mul_zero, mul_one, zero_add, add_zero] at h₁ h₂
    have he := (entries h₁ h₂).2.1
    have hs : d * d = 0 := by
      dsimp [l] at he
      linear_combination -he
    exact mul_self_eq_zero.mp hs
  subst d
  have h₁ := H.mul_mem hg ht
  have h₂ := H.mul_mem ht hg
  rw [aff_mul] at h₁ h₂
  simp only [mul_zero, mul_one, zero_add, add_zero] at h₁ h₂
  have he := (entries h₁ h₂).1
  have hbt : b * t = 0 := by linear_combination -he
  let q : Cp2xCpParam p := ⟨(a, b, c, s, t), hbt⟩
  refine ⟨q, eq_of_generators p hp hH (famOne_isRegular p hp q) hP one_ne_zero
    ⟨hρ, ?_⟩ ⟨ht, ?_⟩ ⟨hg, ?_⟩⟩ <;>
    apply (mem_famOne p hp q ..).mpr <;> simp [q, lamOne]

private theorem family_two (hp : 2 < p) (hH : IsRegular H)
    (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C)
    {a₀ b₀ a b c : ZMod p} (hb₀ : b₀ ≠ 0)
    (hρ : aff p 1 0 0 a₀ b₀ 0 ∈ H) (hσ : aff p 0 1 0 a b c ∈ H) :
    ∃ k r q w, H = famTwo p hp k r q w := by
  let κ := b₀⁻¹
  have hκ : κ ≠ 0 := inv_ne_zero hb₀
  let r := κ * a₀
  let q := -b * κ
  let w := a + -b * r + c * -b
  let k := Units.mk0 κ hκ
  let u := aff p κ 0 0 r 1 0
  let v := aff p q 1 0 w 0 c
  let j := aff p (r + c) 0 1 (-c) 0 0
  have hu : u ∈ H := by simpa [u, r, κ, hb₀] using rho_multiple_mem p hp hρ κ
  have hv : v ∈ H := by
    have hpow := rho_multiple_mem p hp (show aff p κ 0 0 r 1 0 ∈ H from hu) (-b)
    have hh := H.mul_mem hσ hpow
    rw [aff_mul] at hh
    simpa [v, q, w] using hh
  have hcomm : u * v = j * (v * u) := by
    dsimp only [u, v, j]
    rw [aff_mul, aff_mul, aff_mul, aff_eq]
    simp only [mul_zero, mul_one, zero_add, add_zero, and_true]
    exact ⟨by ring, by ring⟩
  have hj : j ∈ H := (H.mul_mem_cancel_right (H.mul_mem hv hu)).mp
    (hcomm ▸ H.mul_mem hu hv)
  -- The commutator is central, so commuting it with v forces c = 0.
  have hj' : (⟨j, hj⟩ : H) ∈ Subgroup.center H := by
    have hc : Nat.card H = p ^ 3 := (card_eq_of_isRegular hH).trans (card_CpCubed p)
    have he : (⟨u, hu⟩ : H) * ⟨v, hv⟩ * (⟨u, hu⟩ : H)⁻¹ * (⟨v, hv⟩ : H)⁻¹ = ⟨j, hj⟩ := by
      apply Subtype.ext
      change u * v * u⁻¹ * v⁻¹ = j
      rw [hcomm]
      simp [mul_assoc]
    rw [← he]
    exact commutator_mem_center p hc _ _
  have h := congrArg Subtype.val ((Subgroup.mem_center_iff.mp hj') ⟨v, hv⟩)
  change v * j = j * v at h
  dsimp only [v, j] at h
  rw [aff_mul, aff_mul, aff_eq] at h
  have hc : c = 0 := by
    have hs : (2 : ZMod p) * c = 0 := by
      have he := h.1.1
      simp only [mul_zero, mul_one, add_zero] at he
      linear_combination he
    exact (mul_eq_zero.mp hs).resolve_left (two_ne_zero_zmod p hp)
  have hj₀ : aff p r 0 1 0 0 0 ∈ H := by simpa [j, hc] using hj
  have hv₀ : aff p q 1 0 w 0 0 ∈ H := by simpa [v, hc] using hv
  refine ⟨k, r, q, w, eq_of_generators p hp hH (famTwo_isRegular p hp k r q w) hP hκ
    ⟨hu, ?_⟩ ⟨hj₀, ?_⟩ ⟨hv₀, ?_⟩⟩ <;>
    apply (mem_famTwo p hp k r q w ..).mpr <;>
    simp [k, lamTwo, div_self hκ]

/-- Theorem S, Steps 2–5: every unitriangular regular subgroup lies in one of the two families. -/
theorem exists_fam_of_isRegular (hp : 2 < p) {H : Subgroup (Hol (CpCubed p))}
    (hH : IsRegular H) (hP : ∀ h ∈ H, ∃ A B C, h.right = triAut p A B C) :
    (∃ q, H = famOne p hp q) ∨ ∃ k r q w, H = famTwo p hp k r q w := by
  obtain ⟨a₀, b₀, c₀, hρ⟩ := aff_at p hH hP 1 0 0
  obtain ⟨s, d, t, hτ⟩ := aff_at p hH hP 0 0 1
  obtain ⟨a, b, c, hσ⟩ := aff_at p hH hP 0 1 0
  have hc₀ := rho_third p hH hP hρ hτ
  subst c₀
  by_cases hb : b₀ = 0
  · subst b₀
    let u := aff p 1 0 0 a₀ 0 0
    let v := aff p 0 1 0 a b c
    let j := aff p a₀ 0 0 0 0 0
    have he : u * v = j * (v * u) := by
      dsimp only [u, v, j]
      rw [aff_mul, aff_mul, aff_mul, aff_eq]
      simp [add_comm]
    have hj : j ∈ H := (H.mul_mem_cancel_right (H.mul_mem hσ hρ)).mp
      (he ▸ H.mul_mem hρ hσ)
    have hk : aff p a₀ 0 0 (a₀ * a₀) 0 0 ∈ H := by
      simpa using rho_multiple_mem p hp hρ a₀
    have hs := (aff_eq p |>.mp (eq_of_left p hH hk hj rfl)).2.1
    have ha₀ := mul_self_eq_zero.mp hs
    subst a₀
    exact Or.inl (family_one p hp hH hP hρ hσ hτ)
  · exact Or.inr (family_two p hp hH hP hb hρ hσ)

end SkewBraces.OrderP3
