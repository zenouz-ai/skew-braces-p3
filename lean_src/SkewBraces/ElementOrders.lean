import SkewBraces.Brace

/-!
# Orders of elements

In a skew brace of order `pⁿ`, `n < p`, with abelian additive group, every element has the same order in both groups.
Write `λ_a = 1 + d`. Then `dⁿ = 0`, so `1 + λ_a + … + λ_a^(q-1) = q u` for `q = pᵏ`, where `u` is invertible.
-/

namespace SkewBraces

open Polynomial Finset

/-- If `dⁿ = 0` and `n < p`, then `1 + (d + 1) + … + (d + 1)^(q-1) = q u` for `q = pᵏ`, with `u` invertible. -/
theorem exists_isUnit_geom_sum {R : Type*} [Ring R] {p n : ℕ} (hp : p.Prime) (hn : n < p) {d : R}
    (hd : d ^ n = 0) (k : ℕ) :
    ∃ u : R, IsUnit u ∧ ∑ i ∈ range (p ^ k), (d + 1) ^ i = ((p ^ k : ℕ) : R) * u := by
  obtain ⟨q, hq⟩ : ∃ q, p ^ k = q + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
  have hdvd : ∀ i < n, p ^ k ∣ (p ^ k).choose (i + 1) := fun i hi => by
    have hc : Nat.Coprime (p ^ k) (i + 1) := Nat.Coprime.pow_left k
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt i.succ_pos (by omega)))
    refine hc.dvd_of_dvd_mul_right ⟨q.choose i, ?_⟩
    rw [hq]
    exact (Nat.add_one_mul_choose_eq q i).symm
  let c : ℕ → ℕ := fun i => (p ^ k).choose (i + 1) / p ^ k
  have hc0 : c 0 = 1 := by simp [c, Nat.div_self (pow_pos hp.pos k)]
  have hsum : ∑ i ∈ range (p ^ k), (d + 1) ^ i =
      ∑ i ∈ range (p ^ k), ((p ^ k).choose (i + 1) : R) * d ^ i := by
    have h := congrArg (aeval d) (geom_sum_X_comp_X_add_one_eq_sum (R := ℤ) (p ^ k))
    simpa [aeval_comp] using h
  refine ⟨∑ i ∈ range (p ^ k), (c i : R) * d ^ i, ?_, ?_⟩
  · rw [hq, sum_range_succ', hc0]
    have hw : ∑ i ∈ range q, (c (i + 1) : R) * d ^ (i + 1) =
        d * ∑ i ∈ range q, (c (i + 1) : R) * d ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_succ', ← mul_assoc, ← mul_assoc, Nat.cast_comm]
    have hcomm : Commute d (∑ i ∈ range q, (c (i + 1) : R) * d ^ i) :=
      Commute.sum_right _ _ _ fun i _ => (Nat.commute_cast d _).mul_right (Commute.self_pow d i)
    rw [hw, pow_zero, Nat.cast_one, mul_one]
    exact IsNilpotent.isUnit_add_one ⟨n, by rw [hcomm.mul_pow, hd, zero_mul]⟩
  · rw [hsum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge i n with hi | hi
    · rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i hi)]
    · rw [pow_eq_zero_of_le hi hd, mul_zero, mul_zero, mul_zero]

/-- A nilpotent endomorphism `d` of an abelian group of order `pⁿ` satisfies `dⁿ = 0`: the images of its powers
become smaller until they are trivial. -/
theorem pow_eq_zero_of_card {V : Type*} [AddCommGroup V] {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card V = p ^ n) {d : AddMonoid.End V} (hd : IsNilpotent d) : d ^ n = 0 := by
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  let W : ℕ → AddSubgroup V := fun i => AddMonoidHom.range (d ^ i : AddMonoid.End V)
  have hzero : ∀ i, W i = ⊥ → d ^ i = 0 := fun i h => AddMonoidHom.range_eq_bot_iff.mp h
  have hsucc : ∀ i, W (i + 1) = (W i).map d := fun i => by
    simp only [W, pow_succ']
    exact (AddMonoidHom.map_range d (d ^ i)).symm
  have hle : ∀ i, W (i + 1) ≤ W i := fun i => by
    rintro _ ⟨x, rfl⟩
    exact ⟨d x, by rw [pow_succ]; rfl⟩
  have key : ∀ i, d ^ i = 0 ∨ ∃ m, Nat.card (W i) = p ^ m ∧ m + i ≤ n := fun i => by
    induction i with
    | zero =>
      obtain ⟨m, hm, h⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ (W 0).card_addSubgroup_dvd_card)
      exact .inr ⟨m, h, hm⟩
    | succ i ih =>
      obtain h | ⟨m, hm, hmi⟩ := ih
      · exact .inl (by rw [pow_succ, h, zero_mul])
      by_cases heq : W (i + 1) = W i
      · obtain ⟨r, hr⟩ := hd
        have hst : ∀ j, W (i + j) = W i := fun j => by
          induction j with
          | zero => rfl
          | succ j ih => rw [← add_assoc, hsucc, ih, ← hsucc, heq]
        refine .inl (hzero _ ?_)
        rw [heq, ← hst r]
        exact AddMonoidHom.range_eq_bot_iff.mpr (by rw [pow_add, hr, mul_zero]; rfl)
      · obtain ⟨m', hm', h'⟩ := (Nat.dvd_prime_pow hp).mp (hm ▸ AddSubgroup.card_dvd_of_le (hle i))
        have : m' ≠ m := fun h => heq (AddSubgroup.eq_of_le_of_card_ge (hle i) (by rw [h', hm, h]))
        exact .inr ⟨m', h', by omega⟩
  obtain h | ⟨m, hm, hmn⟩ := key n
  · exact h
  · obtain rfl : m = 0 := by omega
    exact hzero n ((W n).eq_bot_of_card_eq (by rw [hm, pow_zero]))

/-- An endomorphism `f` of `p`-power order of an abelian `p`-group is unipotent. -/
theorem isNilpotent_sub_one {V : Type*} [AddCommGroup V] {p n k : ℕ} (hp : p.Prime)
    (hcard : Nat.card V = p ^ n) {f : AddMonoid.End V} (hf : f ^ p ^ k = 1) : IsNilpotent (f - 1) := by
  obtain ⟨r, hr⟩ := (Commute.one_right (f - 1)).exists_add_pow_prime_pow_eq hp k
  rw [sub_add_cancel, hf, one_pow, mul_one, mul_assoc] at hr
  have hpow : (f - 1) ^ p ^ k = (p : AddMonoid.End V) * -((f - 1) * r) := by
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    refine add_right_cancel (b := (1 : AddMonoid.End V)) ?_
    rw [zero_add, add_right_comm]
    exact hr.symm
  have hpn : (p : AddMonoid.End V) ^ n = 0 := by
    ext v
    rw [← Nat.cast_pow, ← hcard]
    exact card_nsmul_eq_zero'
  exact ⟨p ^ k * n, by rw [pow_mul, hpow, (Nat.cast_commute p _).mul_pow, hpn, zero_mul]⟩

/-- In a skew brace of order `pⁿ`, `n < p`, with abelian additive group, the `pᵏ`-th power of `a` for `∘` is the image of
the `pᵏ`-th multiple of `a` under an injective endomorphism of `(B, +)`. -/
theorem exists_circ_pow_eq {N : Type*} [CommGroup N] {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (hcard : Nat.card N = p ^ n) (S : SkewBrace N) (a : CircElem S) (k : ℕ) :
    ∃ u : N →* N, Function.Injective u ∧ (a ^ p ^ k).val = u (a.val ^ p ^ k) := by
  have hpow : ∀ m : ℕ, S.holEmbedding (a ^ m).val = S.holEmbedding a.val ^ m := fun m =>
    congrArg Subtype.val (map_pow S.circHom a m)
  have hcirc : Nat.card (CircElem S) = p ^ n :=
    (Nat.card_congr ⟨CircElem.val, CircElem.mk, fun _ => rfl, fun _ => rfl⟩).trans hcard
  let f : AddMonoid.End (Additive N) := MonoidHom.toAdditive (S.lambdaAut a.val).toMonoidHom
  have hiter : ∀ (m : ℕ) (x : N), (f ^ m) (Additive.ofMul x) = Additive.ofMul ((S.lambdaAut a.val ^ m) x) :=
    fun m => by
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [pow_succ, pow_succ]; exact ih _
  have hα : S.lambdaAut a.val ^ p ^ n = 1 := by
    have h := congrArg SemidirectProduct.right (hpow (p ^ n))
    rw [← hcirc, pow_card_eq_one', hcirc] at h
    exact ((map_pow SemidirectProduct.rightHom (S.holEmbedding a.val) (p ^ n)).symm.trans h.symm).trans
      S.lambdaAut_circOne
  have hf : f ^ p ^ n = 1 := AddMonoidHom.ext fun x => (hiter _ x.toMul).trans (by rw [hα]; rfl)
  have hcard' : Nat.card (Additive N) = p ^ n := hcard
  have hd := pow_eq_zero_of_card hp hcard' (isNilpotent_sub_one hp hcard' hf)
  obtain ⟨u, hu, hsum⟩ := exists_isUnit_geom_sum hp hn hd k
  rw [sub_add_cancel, (Nat.cast_commute _ u).eq] at hsum
  have hleft : Additive.ofMul (a ^ p ^ k).val = u (Additive.ofMul (a.val ^ p ^ k)) := by
    have h := congrArg SemidirectProduct.left (hpow (p ^ k))
    rw [hol_pow_left] at h
    have h2 := DFunLike.congr_fun hsum (Additive.ofMul a.val)
    have h3 : (∑ i ∈ range (p ^ k), f ^ i) (Additive.ofMul a.val) =
        ∑ i ∈ range (p ^ k), (f ^ i) (Additive.ofMul a.val) :=
      map_sum (AddMonoidHom.eval (Additive.ofMul a.val) :
        (Additive N →+ Additive N) →+ Additive N) (fun i => f ^ i) _
    refine (congrArg Additive.ofMul h).trans (Eq.trans ?_ (h3.symm.trans h2))
    exact (ofMul_prod _ _).trans (Finset.sum_congr rfl fun i _ => (hiter i a.val).symm)
  have hinj : Function.Injective u := by
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    exact Function.LeftInverse.injective (g := v) fun x => DFunLike.congr_fun hv x
  exact ⟨AddMonoidHom.toMultiplicative u, hinj, hleft⟩

/-- **Proposition 2.4 for abelian `(B, +)`.** In a skew brace of order `pⁿ`, `n < p`, with abelian additive group,
every element has the same order in both groups. -/
theorem orderOf_circElem {N : Type*} [CommGroup N] {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (hcard : Nat.card N = p ^ n) (S : SkewBrace N) (a : CircElem S) : orderOf a = orderOf a.val := by
  have hcirc : Nat.card (CircElem S) = p ^ n :=
    (Nat.card_congr ⟨CircElem.val, CircElem.mk, fun _ => rfl, fun _ => rfl⟩).trans hcard
  have key : ∀ k : ℕ, a ^ p ^ k = 1 ↔ a.val ^ p ^ k = 1 := fun k => by
    obtain ⟨u, hinj, hu⟩ := exists_circ_pow_eq hp hn hcard S a k
    rw [← map_eq_one_iff u hinj, ← hu, ← S.circOne_eq_one]
    exact CircElem.ext_iff
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (hcirc ▸ orderOf_dvd_natCard a)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard a.val)
  refine Nat.dvd_antisymm ?_ ?_
  · rw [hj, orderOf_dvd_iff_pow_eq_one, key, ← hj, pow_orderOf_eq_one]
  · rw [hi, orderOf_dvd_iff_pow_eq_one, ← key, ← hi, pow_orderOf_eq_one]

end SkewBraces
