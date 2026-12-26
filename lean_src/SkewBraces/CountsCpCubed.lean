import SkewBraces.LinesCpCubed

set_option linter.style.header false

/-!
# Counting the regular subgroups of `Hol(C_p³)`

Section 6 of the paper: counting the pairs (regular subgroup, fixed line) in two
ways gives `e'(M₁, C_p³)` and `e'(C_p³, C_p³)`. Byott's formula then gives the numbers of
Hopf–Galois structures.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private abbrev F := ZMod p

private abbrev Abel (q : Cp2xCpParam p) := q.val.2.2.1 = q.val.2.2.2.1

private abbrev Lines := { L : Subgroup (CpCubed p) // Nat.card L = p }

private abbrev Fixed (H : Subgroup (Hol (CpCubed p))) :=
  {L : Lines p // FixesLine p L.val H}

private theorem eq_zpowers_line (L : Lines p) {u : CpCubed p} (hu : u ∈ L.val) (hn : u ≠ 1) :
    Subgroup.zpowers u = L.val :=
  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu)
    (by rw [card_zpowers_point p hn, L.prop])

private theorem card_lines_by_points (P : CpCubed p → Prop) (h1 : P 1) (Q : Lines p → Prop)
    (hQ : ∀ (L : Lines p) (u : CpCubed p), u ∈ L.val → u ≠ 1 → (P u ↔ Q L)) :
    Nat.card {L // Q L} * (p - 1) = Nat.card {u // P u} - 1 := by
  classical
  -- Each nonidentity point generates a unique line.
  let f (v : Σ L : {L // Q L}, {u : L.val.val // u ≠ 1}) : {u : {u // P u} // u ≠ ⟨1, h1⟩} :=
    have hu : v.2.val.val ≠ 1 := fun h => v.2.prop (Subtype.ext h)
    ⟨⟨v.2.val.val, (hQ v.1.val _ v.2.val.prop hu).mpr v.1.prop⟩,
      fun h => hu (congrArg Subtype.val h)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨L, u⟩ ⟨K, v⟩ h
      have he : u.val.val = v.val.val := congrArg (fun u => u.val.val) h
      have hL := eq_zpowers_line p L.val u.val.prop (fun h => u.prop (Subtype.ext h))
      have hK := eq_zpowers_line p K.val v.val.prop (fun h => v.prop (Subtype.ext h))
      rw [he, hK] at hL
      obtain rfl : L = K := Subtype.ext (Subtype.ext hL.symm)
      obtain rfl : u = v := Subtype.ext (Subtype.ext he)
      rfl
    · intro u
      have hu : u.val.val ≠ 1 := fun h => u.prop (Subtype.ext h)
      let L : Lines p := ⟨Subgroup.zpowers u.val.val, card_zpowers_point p hu⟩
      have hm : u.val.val ∈ L.val := Subgroup.mem_zpowers _
      exact ⟨⟨⟨L, (hQ L _ hm hu).mp u.val.prop⟩, ⟨⟨u.val.val, hm⟩,
        fun h => hu (congrArg Subtype.val h)⟩⟩, rfl⟩
  let := Fintype.ofFinite {L // Q L}
  have h := Nat.card_eq_of_bijective f hf
  rw [Nat.card_sigma, card_ne_point] at h
  have hL (L : {L // Q L}) : Nat.card L.val.val = p := L.val.prop
  simpa only [card_ne_point, hL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    Nat.card_eq_fintype_card (α := {L // Q L})] using h

omit [Fact p.Prime] in
private theorem line_number_mul : (p ^ 2 + p + 1) * (p - 1) = p ^ 3 - 1 := by
  rw [Nat.mul_sub, mul_one, show (p ^ 2 + p + 1) * p = p ^ 3 + (p ^ 2 + p) by ring]
  omega

private theorem card_lines : Nat.card (Lines p) = p ^ 2 + p + 1 := by
  have h := card_lines_by_points p (fun _ => True) trivial (fun _ => True) (by simp)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), card_CpCubed] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    (h.trans (line_number_mul p).symm)

private theorem fixed_invariant (α : MulAut (CpCubed p)) (H : Subgroup (Hol (CpCubed p))) :
    Nat.card (Fixed p (H.map (autConjHom α))) = Nat.card (Fixed p H) := by
  let f (β : MulAut (CpCubed p)) (L : Lines p) : Lines p :=
    ⟨L.val.map β.toMonoidHom, (Nat.card_congr
      (L.val.equivMapOfInjective _ β.injective).toEquiv).symm.trans L.prop⟩
  let e : Lines p ≃ Lines p :=
    ⟨f α, f α⁻¹, fun L => Subtype.ext (map_line_inv p α L.val),
      fun L => Subtype.ext (by simpa only [inv_inv] using map_line_inv p α⁻¹ L.val)⟩
  exact (Nat.card_congr (Equiv.subtypeEquiv e fun L => (fixes_map_iff p α L.val H).symm)).symm

private theorem card_incidence (P : Subgroup (Hol (CpCubed p)) → Prop)
    [Fintype (Reg p P)] (hP : ConjInvariant p P) :
    ∑ H : Reg p P, Nat.card (Fixed p H.val) =
      (p ^ 2 + p + 1) * Nat.card (AtLine p P (lineZ p)) := by
  classical
  let := Fintype.ofFinite (Lines p)
  let e : (Σ H : Reg p P, Fixed p H.val) ≃ Σ L : Lines p, AtLine p P L.val :=
    ⟨fun ⟨H, L, h⟩ => ⟨L, H, h⟩, fun ⟨L, H, h⟩ => ⟨H, L, h⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at h
  have hL (L : Lines p) := card_at_line p P hP L.prop
  simp only [hL, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, card_lines] at h
  exact h

private theorem card_fixed_one (hp : 2 < p) (q : Cp2xCpParam p)
    (hq : ¬ Abel p q ∨
      q.val.1 * q.val.2.2.2.2 - q.val.2.2.1 * q.val.2.2.2.1 ≠ 0) :
    Nat.card (Fixed p (famOne p hp q)) = 1 := by
  have : Unique (Fixed p (famOne p hp q)) :=
    ⟨⟨⟨⟨lineZ p, card_lineZ p⟩, fixesLine_lineZ_famOne p hp q⟩⟩,
      fun L => Subtype.ext (Subtype.ext (eq_lineZ_of_fixesLine p hp q hq L.val.prop L.prop))⟩
  exact Nat.card_unique

/-- Step 13: the number of regular subgroups of type `M₁`. -/
theorem ePrime_M1_CpCubed (hp : 3 < p) :
    ePrime (M1 p) (CpCubed p) = (p ^ 3 - 1) * (p ^ 2 + p - 1) * p ^ 2 := by
  classical
  let P (H : Subgroup (Hol (CpCubed p))) := Nonempty (H ≃* M1 p)
  let := Fintype.ofFinite (Reg p P)
  have hi := card_incidence p P (iso_invariant p)
  have hfixed (H : Reg p P) : Nat.card (Fixed p H.val) = 1 := by
    obtain ⟨q, α, he⟩ := exists_autConj_famOne p (Nat.lt_of_succ_lt hp) H.prop.1
    change famOne p (Nat.lt_of_succ_lt hp) q = H.val.map (autConjHom α) at he
    have hq := (famOne_iso_iff p hp q).2.mp (he ▸ (iso_invariant p α H.val).mpr H.prop.2)
    rw [← fixed_invariant p α H.val, ← he]
    exact card_fixed_one p _ q (Or.inl hq)
  simp only [hfixed, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Nat.cast_id] at hi
  change Nat.card (Reg p P) = _
  rw [hi]
  change _ * Nat.card {H : RegSub (M1 p) (CpCubed p) // FixesLine p (lineZ p) H.val} = _
  rw [(card_regular_fixesLine p hp (card_lineZ p)).2, ← mul_assoc, ← mul_assoc, line_number_mul]

/-- Step 13: Byott's formula for the Heisenberg group and elementary abelian type. -/
theorem hgs_M1_CpCubed (hp : 3 < p) :
    hgsCount (M1 p) (CpCubed p) = ((p : ℚ) ^ 2 + p - 1) * p ^ 2 := by
  have hp₁ : 1 < p := (Fact.out : p.Prime).one_lt
  have he₁ : p ^ 3 - p = p * (p ^ 2 - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ']
  have he₂ : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ]
  have h₂ : 1 < p ^ 2 := one_lt_pow₀ hp₁ (by decide)
  have h₃ : 1 < p ^ 3 := one_lt_pow₀ hp₁ (by decide)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  have hp2 : (p : ℚ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h₂.ne')
  have hp3 : (p : ℚ) ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h₃.ne')
  rw [hgsCount, card_mulAut_M1 p (Nat.lt_of_succ_lt hp), card_mulAut_CpCubed,
    he₁, he₂, ePrime_M1_CpCubed p hp]
  push_cast [Nat.cast_sub hp₁.le, Nat.cast_sub h₂.le, Nat.cast_sub h₃.le,
    Nat.cast_sub (show 1 ≤ p ^ 2 + p by omega)]
  field_simp [hp0, hp1, hp2, hp3]

private abbrev qZero : Cp2xCpParam p := ⟨(0, 0, 0, 0, 0), zero_mul _⟩

private abbrev Det (q : Cp2xCpParam p) :=
  q.val.1 * q.val.2.2.2.2 - q.val.2.2.1 * q.val.2.2.2.1

private abbrev PlaneParam (q : Cp2xCpParam p) :=
  Abel p q ∧ Det p q = 0 ∧ q ≠ qZero p

private abbrev FixedTranslation (H : Subgroup (Hol (CpCubed p))) (u : CpCubed p) :=
  SemidirectProduct.inl u ∈ H ∧ ∀ h ∈ H, h.right u = u

private theorem fixed_count_by_points (H : Subgroup (Hol (CpCubed p))) :
    Nat.card (Fixed p H) * (p - 1) = Nat.card {u // FixedTranslation p H u} - 1 := by
  have h1 : FixedTranslation p H 1 :=
    ⟨by rw [map_one]; exact H.one_mem, fun h _ => map_one h.right⟩
  refine card_lines_by_points p (FixedTranslation p H) h1 (fun L => FixesLine p L.val H) ?_
  intro L u hu hn
  rw [← eq_zpowers_line p L hu hn, fixes_zpowers]

private theorem card_point_graph (P : CpCubed p → Prop) (f : F p → F p) (swap : Bool)
    (h : ∀ z x y, P (if swap then pt p z y x else pt p z x y) ↔ y = f x) :
    Nat.card {u // P u} = p ^ 2 := by
  let g : F p × F p → {u // P u} :=
    fun (z, x) => ⟨if swap then pt p z (f x) x else pt p z x (f x), (h z x (f x)).mpr rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨z, x⟩ ⟨w, y⟩ he
      have he' := congrArg Subtype.val he
      cases swap
      · obtain ⟨rfl, rfl, -⟩ := (pt_inj p).mp he'
        rfl
      · obtain ⟨rfl, -, rfl⟩ := (pt_inj p).mp he'
        rfl
    · rintro ⟨u, hu⟩
      obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
      cases swap
      · have hy := (h z x y).mp hu
        exact ⟨(z, x), Subtype.ext (by simp [g, hy])⟩
      · have hx := (h z y x).mp hu
        exact ⟨(z, y), Subtype.ext (by simp [g, hx])⟩
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_prod, Nat.card_zmod, pow_two]

private theorem card_fixed_plane (hp : 2 < p) (q : Cp2xCpParam p) (hq : PlaneParam p q) :
    Nat.card (Fixed p (famOne p hp q)) = p + 1 := by
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  obtain ⟨hs, hd, hn⟩ := hq
  change c = s at hs
  subst s
  let q : Cp2xCpParam p := ⟨(a, b, c, c, t), hbt⟩
  change a * t - c * c = 0 at hd
  change q ≠ qZero p at hn
  have he (z x y : F p) : FixedTranslation p (famOne p hp q) (pt p z x y) ↔
      b * x = 0 ∧ a * x + c * y = 0 ∧ c * x + t * y = 0 := by
    simpa [q] using fixed_point_famOne p hp q z x y
  have hc : Nat.card {u // FixedTranslation p (famOne p hp q) u} = p ^ 2 := by
    by_cases ht : t = 0
    · have hc : c = 0 := mul_self_eq_zero.mp (by simpa [ht] using hd)
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! h
        apply hn
        apply Subtype.ext
        simp [q, h.1, h.2, hc, ht]
      refine card_point_graph p _ (fun _ => 0) true fun z x y => ?_
      change FixedTranslation p (famOne p hp q) (pt p z y x) ↔ _
      rw [he]
      simp only [hc, ht, zero_mul, add_zero, and_true]
      exact ⟨fun h => hab.elim (fun ha => (mul_eq_zero.mp h.2).resolve_left ha)
        (fun hb => (mul_eq_zero.mp h.1).resolve_left hb), fun h => by simp [h]⟩
    · have hb : b = 0 := (mul_eq_zero.mp hbt).resolve_right ht
      refine card_point_graph p _ (fun x => -(c * x) / t) false fun z x y => ?_
      change FixedTranslation p (famOne p hp q) (pt p z x y) ↔ _
      rw [he]
      refine ⟨fun h => (eq_div_iff ht).mpr (by linear_combination h.2.2), ?_⟩
      rintro rfl
      refine ⟨by simp [hb], ?_, ?_⟩
      · field_simp [ht]
        linear_combination x * hd
      · field_simp [ht]
        ring
  have h := fixed_count_by_points p (famOne p hp q)
  rw [hc] at h
  refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (h.trans ?_)
  rw [Nat.mul_sub, mul_one, show (p + 1) * p = p ^ 2 + p by ring]
  omega

private theorem mem_translation (hp : 2 < p) (h : Hol (CpCubed p)) :
    h ∈ famOne p hp (qZero p) ↔ h.right = 1 := by
  obtain ⟨u, α⟩ := h
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  rw [mem_famOne]
  simp [lamOne, triAut_zero]

private theorem translation_map (hp : 2 < p) (α : MulAut (CpCubed p)) :
    (famOne p hp (qZero p)).map (autConjHom α) = famOne p hp (qZero p) := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨h, hh, rfl⟩
    simp [(mem_translation p hp h).mp hh, mem_translation, autConjHom_apply]
  · rw [← Nat.card_congr ((famOne p hp (qZero p)).equivMapOfInjective _
      (autConjHom_injective α)).toEquiv]

private theorem fixed_translation (hp : 2 < p) :
    Nat.card (Fixed p (famOne p hp (qZero p))) = p ^ 2 + p + 1 := by
  rw [← card_lines p]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun L l hl => by
    refine ⟨(mem_translation p hp _).mpr rfl, fun h hh => ?_⟩
    rw [(mem_translation p hp h).mp hh, MulAut.one_apply])

private theorem card_plane_params :
    Nat.card {q : Cp2xCpParam p // q.val.2.1 = 0 ∧ PlaneParam p q} = p ^ 2 - 1 ∧
      Nat.card {q : Cp2xCpParam p // q.val.2.1 ≠ 0 ∧ PlaneParam p q} = (p - 1) * p := by
  classical
  let N := {v : F p // v ≠ 0}
  -- When `b = 0`, the parameters are the nonzero solutions of `a t = c²`, one for each `v ≠ 0`.
  let f (v : {v : F p × F p // v ≠ 0}) : {q : Cp2xCpParam p // q.val.2.1 = 0 ∧ PlaneParam p q} :=
    if ht : v.val.2 = 0 then
      ⟨⟨(v.val.1, 0, 0, 0, 0), zero_mul _⟩, rfl, rfl, by simp [Det],
        fun h => v.prop (Prod.ext (congrArg (fun q : Cp2xCpParam p => q.val.1) h) ht)⟩
    else
      ⟨⟨(v.val.1 * v.val.1 / v.val.2, 0, v.val.1, v.val.1, v.val.2), zero_mul _⟩, rfl, rfl,
        by simp [Det, div_mul_cancel₀ _ ht],
        fun h => ht (congrArg (fun q : Cp2xCpParam p => q.val.2.2.2.2) h)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u, t⟩, hv⟩ ⟨⟨u', t'⟩, hv'⟩ h
      have h := congrArg (fun q => q.val.val) h
      by_cases ht : t = 0 <;> by_cases ht' : t' = 0 <;> simp [f, ht, ht'] at h <;> grind
    · rintro ⟨⟨⟨a, b, c, s, t⟩, _⟩, hb, hab, hd, hn⟩
      obtain rfl : b = 0 := hb
      obtain rfl : c = s := hab
      have hd : a * t = c * c := sub_eq_zero.mp hd
      by_cases ht : t = 0
      · subst t
        obtain rfl : c = 0 := mul_self_eq_zero.mp (by simpa using hd.symm)
        exact ⟨⟨(a, 0), fun h => hn (by obtain rfl := congrArg Prod.fst h; rfl)⟩, by simp [f]⟩
      · exact ⟨⟨(c, t), fun h => ht (congrArg Prod.snd h)⟩, by simp [f, ht, ← hd]⟩
  let e₁ : N × F p ≃ {q : Cp2xCpParam p // q.val.2.1 ≠ 0 ∧ PlaneParam p q} :=
    { toFun := fun (b, a) => ⟨⟨(a, b.val, 0, 0, 0), mul_zero _⟩, b.prop, rfl, by simp [Det],
          fun h => b.prop (congrArg (fun q : Cp2xCpParam p => q.val.2.1) h)⟩
      invFun := fun q => (⟨q.val.val.2.1, q.prop.1⟩, q.val.val.1)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hb, hab, hd, _⟩
        change c = s at hab
        have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
        subst t s
        have hc : c = 0 := mul_self_eq_zero.mp (by simpa [Det] using sub_eq_zero.mp hd)
        subst c
        rfl }
  have : Finite (Cp2xCpParam p) := Subtype.finite
  constructor
  · rw [← Nat.card_eq_of_bijective f hf, card_ne_point, Nat.card_prod, Nat.card_zmod, pow_two]
  · rw [← Nat.card_congr e₁, Nat.card_prod, card_ne_point, Nat.card_zmod]

private theorem line_number_gt : p + 1 < p ^ 2 + p + 1 := by
  have := pow_pos (Fact.out : p.Prime).pos 2
  omega

private theorem fixed_abelian (hp : 3 < p) (q : Cp2xCpParam p) (hq : Abel p q) :
    Nat.card (Fixed p (famOne p (Nat.lt_of_succ_lt hp) q)) = p + 1 ↔ PlaneParam p q := by
  refine ⟨fun h => ⟨hq, ?_, ?_⟩, card_fixed_plane p _ q⟩
  · by_contra hd
    have he := card_fixed_one p (Nat.lt_of_succ_lt hp) q (Or.inr hd)
    rw [h] at he
    omega
  · rintro rfl
    rw [fixed_translation] at h
    exact (line_number_gt p).ne' h

private abbrev IsCpCubed (H : Subgroup (Hol (CpCubed p))) := Nonempty (H ≃* CpCubed p)

private abbrev PlaneType (H : Subgroup (Hol (CpCubed p))) :=
  IsCpCubed p H ∧ Nat.card (Fixed p H) = p + 1

private theorem card_plane_type (hp : 3 < p) :
    Nat.card (Reg p (PlaneType p)) = (p ^ 2 + p + 1) * (p ^ 2 - 1) := by
  classical
  let := Fintype.ofFinite (Reg p (PlaneType p))
  have hinv : ConjInvariant p (PlaneType p) := fun α H =>
    and_congr (iso_invariant p α H) (by rw [fixed_invariant])
  have hc := card_incidence p (PlaneType p) hinv
  have hs (H : Reg p (PlaneType p)) := H.prop.2.2
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.cast_id] at hc
  rw [card_at_Z p (Nat.lt_of_succ_lt hp) (PlaneType p) hinv (PlaneParam p) (fun q => by
    refine ⟨fun h => (fixed_abelian p hp q ((famOne_iso_iff p hp q).1.mp h.1)).mp h.2,
      fun h => ⟨(famOne_iso_iff p hp q).1.mpr h.1, card_fixed_plane p _ q h⟩⟩),
    (card_plane_params p).1, (card_plane_params p).2, ← mul_assoc (p + 1), square_sub_one] at hc
  exact Nat.eq_of_mul_eq_mul_right (show 0 < p + 1 by omega) (hc.trans (by ring))

private theorem fixed_abelian_cases (hp : 3 < p) (H : Reg p (IsCpCubed p)) :
    Nat.card (Fixed p H.val) = 1 ∨ Nat.card (Fixed p H.val) = p + 1 ∨
      Nat.card (Fixed p H.val) = p ^ 2 + p + 1 ∧
        H.val = famOne p (Nat.lt_of_succ_lt hp) (qZero p) := by
  obtain ⟨q, α, he⟩ := exists_autConj_famOne p (Nat.lt_of_succ_lt hp) H.prop.1
  change famOne p (Nat.lt_of_succ_lt hp) q = H.val.map (autConjHom α) at he
  have hq := (famOne_iso_iff p hp q).1.mp (he ▸ (iso_invariant p α H.val).mpr H.prop.2)
  rw [← fixed_invariant p α H.val, ← he]
  by_cases h0 : q = qZero p
  · subst q
    refine Or.inr (Or.inr ⟨fixed_translation p _, ?_⟩)
    exact Subgroup.map_injective (autConjHom_injective α)
      (he.symm.trans (translation_map p _ α).symm)
  · by_cases hd : Det p q = 0
    · exact Or.inr (Or.inl (card_fixed_plane p _ q ⟨hq, hd, h0⟩))
    · exact Or.inl (card_fixed_one p _ q (Or.inr hd))

private theorem sum_indicator {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] (k : ℕ) :
    (∑ a : A, if P a then k else 0) = Nat.card {a // P a} * k := by
  classical
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_id]

/-- Step 14: the number of elementary abelian regular subgroups. -/
theorem ePrime_CpCubed_CpCubed (hp : 3 < p) :
    ePrime (CpCubed p) (CpCubed p) = (p ^ 4 + p ^ 3 - 1) * p ^ 2 := by
  classical
  let A := Reg p (IsCpCubed p)
  let := Fintype.ofFinite A
  let n := p ^ 2 + p + 1
  let f (H : A) := Nat.card (Fixed p H.val)
  let T : A := ⟨famOne p (Nat.lt_of_succ_lt hp) (qZero p), famOne_isRegular p _ _,
    famOne_iso_CpCubed p hp _ rfl⟩
  have hT : f T = n := fixed_translation p (Nat.lt_of_succ_lt hp)
  have hn : p + 1 < n := line_number_gt p
  have hsmall : 1 < p + 1 := by have := (Fact.out : p.Prime).pos; omega
  -- Each subgroup contributes one line, plus the excess from a plane or the whole space.
  have hsum (H : A) : f H = 1 + (if f H = p + 1 then p else 0) +
      (if f H = n then n - 1 else 0) := by
    rcases fixed_abelian_cases p hp H with h | h | ⟨h, -⟩
    · change f H = 1 at h
      simp [h, (hsmall.trans hn).ne]
    · change f H = p + 1 at h
      simp [h, hn.ne, add_comm]
    · change f H = n at h
      simp only [h, hn.ne', ite_false, ite_true, add_zero]
      omega
  have hc₁ : Nat.card {H : A // f H = p + 1} = n * (p ^ 2 - 1) :=
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun H => IsRegular H ∧ IsCpCubed p H)
      (fun H => Nat.card (Fixed p H) = p + 1))).trans <|
      (Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_assoc))).trans (card_plane_type p hp)
  have hc₂ : Nat.card {H : A // f H = n} = 1 := by
    have : Unique {H : A // f H = n} :=
      ⟨⟨⟨T, hT⟩⟩, fun H => Subtype.ext (Subtype.ext (by
        rcases fixed_abelian_cases p hp H.val with h | h | ⟨-, h⟩
        · exact ((hsmall.trans hn).ne (h.symm.trans H.prop)).elim
        · exact (hn.ne (h.symm.trans H.prop)).elim
        · exact h))⟩
    exact Nat.card_unique
  have hI : (∑ H : A, f H) = n * ((p ^ 2 + p - 1) * p ^ 2) := by
    have h := card_incidence p (IsCpCubed p) (iso_invariant p)
    change _ = n * Nat.card
      {H : RegSub (CpCubed p) (CpCubed p) // FixesLine p (lineZ p) H.val} at h
    rwa [(card_regular_fixesLine p hp (card_lineZ p)).1] at h
  have hs : (∑ H : A, f H) =
      ∑ H : A, (1 + (if f H = p + 1 then p else 0) + (if f H = n then n - 1 else 0)) :=
    Finset.sum_congr rfl (fun H _ => hsum H)
  rw [hs] at hI
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id, mul_one, ← Nat.card_eq_fintype_card, sum_indicator, hc₁, hc₂, one_mul] at hI
  have he : (p ^ 4 + p ^ 3 - 1) * p ^ 2 + n * (p ^ 2 - 1) * p + (n - 1) =
      n * ((p ^ 2 + p - 1) * p ^ 2) := by
    have hp₁ := (Fact.out : p.Prime).one_le
    have h₂ := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
    have h₃ := Nat.one_le_pow 3 p (Fact.out : p.Prime).pos
    zify [h₂, show 1 ≤ p ^ 2 + p by omega, show 1 ≤ p ^ 4 + p ^ 3 by omega,
      show 1 ≤ n by omega]
    dsimp [n]
    ring
  exact Nat.add_right_cancel (Nat.add_right_cancel (hI.trans he.symm))

/-- Step 14: Byott's formula for elementary abelian source and target. -/
theorem hgs_CpCubed_CpCubed (hp : 3 < p) :
    hgsCount (CpCubed p) (CpCubed p) = ((p : ℚ) ^ 4 + p ^ 3 - 1) * p ^ 2 := by
  rw [hgsCount_self, ePrime_CpCubed_CpCubed p hp]
  have h := Nat.one_le_pow 3 p (Fact.out : p.Prime).pos
  push_cast [Nat.cast_sub (show 1 ≤ p ^ 4 + p ^ 3 by omega)]
  rfl

end SkewBraces.OrderP3
