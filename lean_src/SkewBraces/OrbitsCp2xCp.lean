import SkewBraces.ConjCp2xCp

set_option linter.style.header false

/-!
# Parameter orbits for `C_{p²} × C_p`

For `c = s` the invariants are the square classes of `bc` and `D = at - cs`
in the first two cases, and the vanishing of `c` and (when `c = 0`) `a` in the third.
For `c ≠ s` they are `s/d` and the square class of `bd`, or `D/d²`, or
`s/d` with an extra orbit when `c + s = 0` and `a ≠ 0`, where `d = c - s`.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

private def squareSign (x : ZMod p) : Bool := decide (quadraticChar (ZMod p) x = 1)

private def squareClass (x : ZMod p) : Option Bool :=
  if x = 0 then none else some (squareSign p x)

private def squareRep (ν : (ZMod p)ˣ) (e : Bool) : ZMod p :=
  if e then 1 else ν

private def classRep (ν : (ZMod p)ˣ) : Option Bool → ZMod p
  | none => 0
  | some e => squareRep p ν e

private lemma squareSign_div_sq (x k : ZMod p) (hk : k ≠ 0) :
    squareSign p (x / k ^ 2) = squareSign p x := by
  have h := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ x (pow_ne_zero 2 hk))
  rw [map_mul, quadraticChar_sq_one' hk, mul_one] at h
  simp only [squareSign, h]

private lemma squareClass_div_sq (x k : ZMod p) (hk : k ≠ 0) :
    squareClass p (x / k ^ 2) = squareClass p x := by
  simp [squareClass, div_eq_zero_iff, hk, squareSign_div_sq]

private lemma squareRep_ne_zero (ν : (ZMod p)ˣ) (e : Bool) :
    squareRep p ν e ≠ 0 := by
  cases e <;> simp [squareRep]

private lemma squareSign_rep (ν : (ZMod p)ˣ) (hν : quadraticChar (ZMod p) ν = -1)
    (e : Bool) : squareSign p (squareRep p ν e) = e := by
  cases e <;> simp [squareSign, squareRep, hν]

private lemma squareClass_rep (ν : (ZMod p)ˣ) (hν : quadraticChar (ZMod p) ν = -1)
    (e : Option Bool) : squareClass p (classRep p ν e) = e := by
  cases e <;> simp [classRep, squareClass, squareRep_ne_zero, squareSign_rep, hν]

private lemma exists_square_factor (ν : (ZMod p)ˣ) (hν : quadraticChar (ZMod p) ν = -1)
    (x : ZMod p) (hx : x ≠ 0) :
    ∃ k : (ZMod p)ˣ, x = squareRep p ν (squareSign p x) * (k : ZMod p) ^ 2 := by
  let e := squareRep p ν (squareSign p x)
  have he : e ≠ 0 := squareRep_ne_zero p ν _
  have hχ : quadraticChar (ZMod p) x = quadraticChar (ZMod p) e := by
    rcases quadraticChar_dichotomy hx with h | h <;>
      simp [e, squareRep, squareSign, h, hν]
  have hχdiv := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ x he)
  rw [map_mul, hχ] at hχdiv
  have hχe : quadraticChar (ZMod p) e ≠ 0 := mt quadraticChar_eq_zero_iff.mp he
  have hsq := (quadraticChar_one_iff_isSquare (div_ne_zero hx he)).mp
    (mul_right_cancel₀ hχe (hχdiv.trans (one_mul _).symm))
  obtain ⟨k, hk⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (div_ne_zero hx he) (by simpa using hk)
  exact ⟨Units.mk0 k hk0, by simpa [mul_comm] using (div_eq_iff he).mp hk⟩

private lemma exists_class_factor (ν : (ZMod p)ˣ) (hν : quadraticChar (ZMod p) ν = -1)
    (x : ZMod p) :
    ∃ k : (ZMod p)ˣ, x = classRep p ν (squareClass p x) * (k : ZMod p) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by simp [squareClass, classRep]⟩
  · simpa [squareClass, hx, classRep] using exists_square_factor p ν hν x hx

private def orbitEquiv {Q I : Type} {R : Q → Q → Prop} (inv : Q → I) (nf : I → Q)
    (hinv : ∀ q q', R q q' → inv q = inv q') (hreach : ∀ q, R q (nf (inv q)))
    (hnf : ∀ i, inv (nf i) = i) : Quot R ≃ I where
  toFun := Quot.lift inv hinv
  invFun := Quot.mk R ∘ nf
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk q => exact (Quot.sound (hreach q)).symm
  right_inv := hnf

-- Step 14: after choosing the rescalings, the free entry r kills a.
private lemma normalize_b (a b c s : ZMod p) (hb : b ≠ 0) (l n : (ZMod p)ˣ) :
    ∃ r, (cp2xCpConjParam p l r 0 n ⟨(a, b, c, s, 0), mul_zero b⟩).val =
      (0, b * n / l ^ 2, c / n, s / n, 0) := by
  let A := a / (l : ZMod p) + b * (c - s) / (2 * l) * (1 / l - 1)
  have hl := Units.ne_zero l
  refine ⟨-A * (l : ZMod p) ^ 2 / b, ?_⟩
  simp only [cp2xCpConjParam, mul_zero, zero_div, sub_zero, add_zero, zero_pow,
    OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, zero_mul, Prod.mk.injEq, and_true]
  change A + (-A * (l : ZMod p) ^ 2 / b) * b / l ^ 2 = 0
  field_simp [hb, hl]
  ring

-- Step 15: first make s = 0 and t = 1, then read a from the determinant.
private lemma normalize_t (a c s t : ZMod p) (ht : t ≠ 0) (n : (ZMod p)ˣ) :
    ∃ (l : (ZMod p)ˣ) (m : ZMod p),
      (cp2xCpConjParam p l 0 m n ⟨(a, 0, c, s, t), zero_mul t⟩).val =
        ((a * t - c * s) / (n : ZMod p) ^ 2, 0, (c - s) / n, 0, 1) := by
  have hn := Units.ne_zero n
  let l := Units.mk0 ((n : ZMod p) ^ 2 / t) (div_ne_zero (pow_ne_zero 2 hn) ht)
  let m := s * (n : ZMod p) / t
  let q : Cp2xCpParam p := ⟨(a, 0, c, s, t), zero_mul t⟩
  let q' := cp2xCpConjParam p l 0 m n q
  have hs' : q'.val.2.2.2.1 = 0 := by
    change s / n - t * (s * n / t) / (n : ZMod p) ^ 2 = 0
    field_simp [hn, ht]
    ring
  have ht' : q'.val.2.2.2.2 = 1 := by
    change t * ((n : ZMod p) ^ 2 / t) / (n : ZMod p) ^ 2 = 1
    field_simp [hn, ht]
  have hc' := cp2xCpConjParam_sub p l 0 m n q
  have ha' := cp2xCpConjParam_det p l 0 m n q rfl
  rw [hs', sub_zero] at hc'
  rw [hs', ht', mul_one, mul_zero, sub_zero] at ha'
  have hb' : q'.val.2.1 = 0 := by
    change 0 * n / (l : ZMod p) ^ 2 = 0
    simp
  exact ⟨l, m, Prod.ext ha' (Prod.ext hb' (Prod.ext hc' (Prod.ext hs' ht')))⟩

private abbrev EqParam := {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1}

private abbrev EqIndex := Option Bool ⊕ Option Bool ⊕ Option Bool

private def eqInvariant (q : Cp2xCpParam p) : EqIndex :=
  let a := q.val.1
  let b := q.val.2.1
  let c := q.val.2.2.1
  let s := q.val.2.2.2.1
  let t := q.val.2.2.2.2
  if b ≠ 0 then .inl (squareClass p (b * c))
  else if t ≠ 0 then .inr (.inl (squareClass p (a * t - c * s)))
  else .inr (.inr (if c ≠ 0 then none else some (decide (a ≠ 0))))

private def eqNormalForm (ν : (ZMod p)ˣ) : EqIndex → EqParam p
  | .inl e => ⟨⟨(0, 1, classRep p ν e, classRep p ν e, 0), by simp⟩, rfl⟩
  | .inr (.inl e) => ⟨⟨(classRep p ν e, 0, 0, 0, 1), by simp⟩, rfl⟩
  | .inr (.inr none) => ⟨⟨(0, 0, 1, 1, 0), by simp⟩, rfl⟩
  | .inr (.inr (some e)) => ⟨⟨((if e then 1 else 0), 0, 0, 0, 0), by simp⟩, rfl⟩

/-- Steps 14–16 give nine parameter orbits on the locus `c = s`. -/
theorem card_orbits_of_eq (hp : 2 < p) :
    Nat.card (Quot (fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} =>
      ∃ (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ),
        q'.val = cp2xCpConjParam p l r m n q.val)) = 9 := by
  obtain ⟨ν, hν⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have h2 := two_ne_zero_zmod p hp
  refine (Nat.card_congr (orbitEquiv (fun q : EqParam p => eqInvariant p q.val)
    (eqNormalForm p ν) ?_ ?_ ?_)).trans ?_
  · rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hcs⟩ q' ⟨l, r, m, n, hq'⟩
    change b * t = 0 at hbt
    change c = s at hcs
    subst s
    dsimp only at hq' ⊢
    rw [hq']
    have hl := Units.ne_zero l
    have hn := Units.ne_zero n
    by_cases hb : b = 0
    · subst b
      by_cases ht : t = 0
      · subst t
        by_cases hc : c = 0
        · subst c
          simp [eqInvariant, cp2xCpConjParam, div_eq_zero_iff, hl, -one_div, -ZMod.inv_coe_unit]
        · simp [eqInvariant, cp2xCpConjParam, div_eq_zero_iff, hn, hc,
            -one_div, -ZMod.inv_coe_unit]
      · let q : Cp2xCpParam p := ⟨(a, 0, c, c, t), zero_mul t⟩
        let q₁ := cp2xCpConjParam p l r m n q
        have ht' : q₁.val.2.2.2.2 ≠ 0 :=
          div_ne_zero (mul_ne_zero ht hl) (pow_ne_zero 2 hn)
        change eqInvariant p q = eqInvariant p q₁
        have hb' : q₁.val.2.1 = 0 := by
          change 0 * n / (l : ZMod p) ^ 2 = 0
          simp
        simp only [eqInvariant, hb', show q.val.2.1 = 0 from rfl, ne_eq, not_true_eq_false,
          ite_false, ht', show q.val.2.2.2.2 ≠ 0 from ht, not_false_eq_true, ite_true,
          Sum.inr.injEq, Sum.inl.injEq]
        rw [cp2xCpConjParam_det p l r m n q rfl, squareClass_div_sq p _ _ hn]
    · have ht := (mul_eq_zero.mp hbt).resolve_left hb
      subst t
      have hbc : b * n / (l : ZMod p) ^ 2 * (c / n) = b * c / (l : ZMod p) ^ 2 := by
        field_simp [hl, hn]
      simp [eqInvariant, cp2xCpConjParam, div_eq_zero_iff, hl, hn, hb, hbc,
        squareClass_div_sq p _ _ hl, -one_div, -ZMod.inv_coe_unit]
  · rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hcs⟩
    change b * t = 0 at hbt
    change c = s at hcs
    subst s
    by_cases hb : b = 0
    · subst b
      by_cases ht : t = 0
      · subst t
        by_cases hc : c = 0
        · subst c
          rcases eq_or_ne a 0 with rfl | ha
          · refine ⟨1, 0, 0, 1, Subtype.ext ?_⟩
            simp [eqInvariant, eqNormalForm, cp2xCpConjParam]
          · refine ⟨Units.mk0 a ha, 0, 0, 1, Subtype.ext ?_⟩
            simp [eqInvariant, eqNormalForm, cp2xCpConjParam, ha]
        · refine ⟨1, 0, a / 2, Units.mk0 c hc, Subtype.ext ?_⟩
          simp [eqInvariant, eqNormalForm, cp2xCpConjParam, hc]
          field_simp [hc, h2]
          ring
      · obtain ⟨n, hn⟩ := exists_class_factor p ν hν (a * t - c * c)
        obtain ⟨l, m, hm⟩ := normalize_t p a c c t ht n
        refine ⟨l, 0, m, n, Subtype.ext ?_⟩
        rw [hm]
        simp [eqInvariant, eqNormalForm, ht,
          (div_eq_iff (pow_ne_zero 2 (Units.ne_zero n))).mpr hn]
    · have ht := (mul_eq_zero.mp hbt).resolve_left hb
      subst t
      obtain ⟨l, hl⟩ := exists_class_factor p ν hν (b * c)
      let n := Units.mk0 ((l : ZMod p) ^ 2 / b)
        (div_ne_zero (pow_ne_zero 2 (Units.ne_zero l)) hb)
      obtain ⟨r, hr⟩ := normalize_b p a b c c hb l n
      refine ⟨l, r, 0, n, Subtype.ext ?_⟩
      rw [hr]
      have hb' : b * n / (l : ZMod p) ^ 2 = 1 := by
        dsimp [n]
        field_simp [hb, Units.ne_zero l]
      have hc' : c / (n : ZMod p) = classRep p ν (squareClass p (b * c)) := by
        dsimp [n]
        rw [div_div_eq_mul_div, mul_comm c]
        exact (div_eq_iff (pow_ne_zero 2 (Units.ne_zero l))).mpr hl
      simp [eqInvariant, eqNormalForm, hb, hb', hc']
  · rintro (e | e | _ | e)
    · simp [eqInvariant, eqNormalForm, squareClass_rep, hν]
    · simp [eqInvariant, eqNormalForm, squareClass_rep, hν]
    · simp [eqInvariant, eqNormalForm]
    · cases e <;> simp [eqInvariant, eqNormalForm]
  · simp [EqIndex, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option]

private abbrev NeParam := {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1}

private abbrev NeIndex := (ZMod p × Bool) ⊕ ZMod p ⊕ Option (ZMod p)

private def neInvariant (q : Cp2xCpParam p) : NeIndex p :=
  let a := q.val.1
  let b := q.val.2.1
  let c := q.val.2.2.1
  let s := q.val.2.2.2.1
  let t := q.val.2.2.2.2
  let d := c - s
  if b ≠ 0 then .inl (s / d, squareSign p (b * d))
  else if t ≠ 0 then .inr (.inl ((a * t - c * s) / d ^ 2))
  else .inr (.inr (if c + s = 0 ∧ a ≠ 0 then none else some (s / d)))

private def neNormalForm (ν : (ZMod p)ˣ) : NeIndex p → NeParam p
  | .inl (u, e) => ⟨⟨(0, squareRep p ν e, u + 1, u, 0), by simp⟩, by simp⟩
  | .inr (.inl v) => ⟨⟨(v, 0, 1, 0, 1), by simp⟩, by simp⟩
  | .inr (.inr none) => ⟨⟨(1, 0, -(1 / 2) + 1, -(1 / 2), 0), by simp⟩, by simp⟩
  | .inr (.inr (some u)) => ⟨⟨(0, 0, u + 1, u, 0), by simp⟩, by simp⟩

/-- Steps 14–16 give `4 * p + 1` parameter orbits on the locus `c ≠ s`. -/
theorem card_orbits_of_ne (hp : 2 < p) :
    Nat.card (Quot (fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} =>
      ∃ (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ),
        q'.val = cp2xCpConjParam p l r m n q.val)) = 4 * p + 1 := by
  obtain ⟨ν, hν⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have h2 := two_ne_zero_zmod p hp
  refine (Nat.card_congr (orbitEquiv (fun q : NeParam p => neInvariant p q.val)
    (neNormalForm p ν) ?_ ?_ ?_)).trans ?_
  · rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, _⟩ q' ⟨l, r, m, n, hq'⟩
    change b * t = 0 at hbt
    have hl := Units.ne_zero l
    have hn := Units.ne_zero n
    dsimp only at hq' ⊢
    rw [hq']
    have hu : (s / n) / ((c - s) / n) = s / (c - s) :=
      div_div_div_cancel_right₀ hn _ _
    by_cases hb : b = 0
    · subst b
      by_cases ht : t = 0
      · subst t
        have hdiff : c / n - s / n = (c - s) / n := by rw [sub_div]
        have hsum : c / n + s / n = (c + s) / n := by rw [add_div]
        by_cases hs : c + s = 0
        · simp [neInvariant, cp2xCpConjParam, hsum, hdiff, hu, hs, div_eq_zero_iff, hl,
            -one_div, -ZMod.inv_coe_unit]
        · simp [neInvariant, cp2xCpConjParam, hsum, hdiff, hu, hs, div_eq_zero_iff, hn,
            -one_div, -ZMod.inv_coe_unit]
      · let q : Cp2xCpParam p := ⟨(a, 0, c, s, t), zero_mul t⟩
        let q₁ := cp2xCpConjParam p l r m n q
        have hD := cp2xCpConjParam_det p l r m n q rfl
        have hd' := cp2xCpConjParam_sub p l r m n q
        have ht' : q₁.val.2.2.2.2 ≠ 0 :=
          div_ne_zero (mul_ne_zero ht hl) (pow_ne_zero 2 hn)
        change neInvariant p q = neInvariant p q₁
        have hb' : q₁.val.2.1 = 0 := by
          change 0 * n / (l : ZMod p) ^ 2 = 0
          simp
        simp only [neInvariant, hb', show q.val.2.1 = 0 from rfl, ne_eq, not_true_eq_false,
          ite_false, ht', show q.val.2.2.2.2 ≠ 0 from ht, not_false_eq_true, ite_true,
          Sum.inr.injEq, Sum.inl.injEq]
        rw [hD, hd']
        simp [q, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hn)]
    · have ht := (mul_eq_zero.mp hbt).resolve_left hb
      subst t
      have hdiff : c / n - s / n = (c - s) / n := by rw [sub_div]
      have hbd : b * n / (l : ZMod p) ^ 2 * ((c - s) / n) =
          b * (c - s) / (l : ZMod p) ^ 2 := by field_simp [hl, hn]
      simp [neInvariant, cp2xCpConjParam, div_eq_zero_iff, hl, hn, hb, hdiff, hu, hbd,
        squareSign_div_sq p _ _ hl, -one_div, -ZMod.inv_coe_unit]
  · rintro ⟨⟨⟨a, b, c, s, t⟩, hbt⟩, hcs⟩
    change b * t = 0 at hbt
    change c ≠ s at hcs
    have hd := sub_ne_zero.mpr hcs
    let n := Units.mk0 (c - s) hd
    have hc : c / (c - s) = s / (c - s) + 1 := by
      rw [← div_self hd, ← add_div]
      congr 1
      ring
    by_cases hb : b = 0
    · subst b
      by_cases ht : t = 0
      · subst t
        by_cases hs : c + s = 0
        · by_cases ha : a = 0
          · subst a
            refine ⟨1, 0, 0, n, Subtype.ext ?_⟩
            simp [neInvariant, neNormalForm, cp2xCpConjParam, n, hc]
          · have hs' : s / (c - s) = -(1 / 2) := by
              field_simp [hd, h2]
              linear_combination hs
            refine ⟨Units.mk0 a ha, 0, 0, n, Subtype.ext ?_⟩
            simp [neInvariant, neNormalForm, cp2xCpConjParam, n, hs, ha, hc, hs']
        · refine ⟨1, 0, a * (c - s) / (c + s), n, Subtype.ext ?_⟩
          simp [neInvariant, neNormalForm, cp2xCpConjParam, n, hs, hc]
          field_simp [hd, hs]
          ring
      · obtain ⟨l, m, hm⟩ := normalize_t p a c s t ht n
        refine ⟨l, 0, m, n, Subtype.ext ?_⟩
        rw [hm]
        simp [neInvariant, neNormalForm, ht, n, hd]
    · have ht := (mul_eq_zero.mp hbt).resolve_left hb
      subst t
      obtain ⟨l, hl⟩ := exists_square_factor p ν hν _ (mul_ne_zero hb hd)
      obtain ⟨r, hr⟩ := normalize_b p a b c s hb l n
      refine ⟨l, r, 0, n, Subtype.ext ?_⟩
      rw [hr]
      simp [neInvariant, neNormalForm, hb, n, hc,
        (div_eq_iff (pow_ne_zero 2 (Units.ne_zero l))).mpr hl]
  · rintro (⟨u, e⟩ | v | _ | u)
    · simp [neInvariant, neNormalForm, squareRep_ne_zero, squareSign_rep, hν]
    · simp [neInvariant, neNormalForm]
    · have hs : -(1 / 2 : ZMod p) + 1 + -(1 / 2) = 0 := by
        field_simp [h2]
        ring
      simp [neInvariant, neNormalForm, hs, -one_div]
    · simp [neInvariant, neNormalForm]
  · simp [NeIndex, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_option, ZMod.card]
    omega

end SkewBraces.OrderP3
