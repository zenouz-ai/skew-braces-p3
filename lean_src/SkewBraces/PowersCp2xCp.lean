import SkewBraces.AutCp2xCp

/-!
# Powers in `N ⋊ P` and `Z ⊆ H` for `N = C_{p²} × C_p`

Steps 2 and 3 of the classification: for `p > 3` and `α ∈ P`, one has
`[v, α]^p = [pv, 1]`, so every regular subgroup contains `Z = ⟨p e₁⟩` and
the right component depends only on the class of the left component in `V`.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

private instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private theorem sylAut_pow (A B C : ZMod p) (k : ℕ) :
    sylAut p A B C ^ k =
      sylAut p ((k : ZMod p) * A + (k.choose 2 : ZMod p) * (B * C))
        ((k : ZMod p) * B) ((k : ZMod p) * C) := by
  induction k with
  | zero =>
    simp [sylAut_zero]
  | succ k ih =>
    calc
      sylAut p A B C ^ (k + 1)
          = sylAut p A B C ^ k * sylAut p A B C := pow_succ _ _
      _ = sylAut p ((k : ZMod p) * A + (k.choose 2 : ZMod p) * (B * C))
            ((k : ZMod p) * B) ((k : ZMod p) * C) * sylAut p A B C :=
          congrArg (· * sylAut p A B C) ih
      _ = sylAut p
            (((k : ZMod p) * A + (k.choose 2 : ZMod p) * (B * C)) + A +
              ((k : ZMod p) * C) * B)
            (((k : ZMod p) * B) + B) (((k : ZMod p) * C) + C) :=
          sylAut_mul p _ _ _ _ _ _
      _ = sylAut p (((k + 1 : ℕ) : ZMod p) * A + ((k + 1).choose 2 : ZMod p) * (B * C))
            (((k + 1 : ℕ) : ZMod p) * B) (((k + 1 : ℕ) : ZMod p) * C) := by
          congr 1
          · simp only [Nat.cast_succ, Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add]
            ring
          · simp [Nat.cast_succ, add_mul]
          · simp [Nat.cast_succ, add_mul]

private theorem sum_range_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range n, i.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ']
    exact add_comm _ _

/-- Step 2: `[v, α]^p = [p v, 1]` whenever `α` lies in `P`. -/
theorem hol_cp2xCp_pow_p (hp : 3 < p) {h : Hol (Cp2xCp p)} {A B C : ZMod p}
    (hh : h.right = sylAut p A B C) : h ^ p = SemidirectProduct.inl (h.left ^ p) := by
  have hp2 : 2 < p := Nat.lt_trans (by decide) hp
  have hterm (i : ℕ) :
      (h.right ^ i) h.left =
        (ofAdd (toAdd h.left.1 +
            mulP p (((i : ZMod p) * A + (i.choose 2 : ZMod p) * (B * C)) *
                redP p (toAdd h.left.1) +
              (i : ZMod p) * C * toAdd h.left.2)),
          ofAdd (toAdd h.left.2 + (i : ZMod p) * B * redP p (toAdd h.left.1))) := by
    have hL : h.left = (ofAdd (toAdd h.left.1), ofAdd (toAdd h.left.2)) := by simp
    rw [hh, sylAut_pow, hL, sylAut_apply]
    simp
  have hsum1 : ∑ i ∈ Finset.range p, (i : ZMod p) = 0 := by
    rw [← Nat.cast_sum, Finset.sum_range_id, ← Nat.choose_two_right]
    exact choose_p_eq_zero p (by decide) hp2
  have hsum2 : ∑ i ∈ Finset.range p, (i.choose 2 : ZMod p) = 0 := by
    rw [← Nat.cast_sum, sum_range_choose_two]
    exact choose_p_eq_zero p (by decide) hp
  have hleft : (h ^ p).left = h.left ^ p := by
    rw [hol_pow_left, Finset.prod_congr rfl fun i _ => hterm i, cp2xCp_pow_p]
    apply Prod.ext
    · rw [Prod.fst_prod, ← ofAdd_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        ← map_sum]
      have hcoeff :
          ∑ i ∈ Finset.range p,
              (((i : ZMod p) * A + (i.choose 2 : ZMod p) * (B * C)) *
                  redP p (toAdd h.left.1) +
                (i : ZMod p) * C * toAdd h.left.2) = 0 := by
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [← Finset.sum_mul, hsum1, hsum2, zero_mul, add_zero]
      rw [hcoeff, map_zero, add_zero, nsmul_eq_mul]
    · rw [Prod.snd_prod, ← ofAdd_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
      have hcoeff :
          ∑ i ∈ Finset.range p, (i : ZMod p) * B * redP p (toAdd h.left.1) = 0 := by
        simp only [← Finset.sum_mul, hsum1, zero_mul]
      rw [hcoeff, add_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rfl
  have hright : (h ^ p).right = 1 := by
    rw [show (h ^ p).right = h.right ^ p from map_pow SemidirectProduct.rightHom h p, hh,
      sylAut_pow]
    have hA : (p : ZMod p) * A + (p.choose 2 : ZMod p) * (B * C) = 0 := by
      rw [ZMod.natCast_self, choose_p_eq_zero p (by decide) hp2]
      simp
    rw [hA, ZMod.natCast_self, zero_mul, zero_mul, sylAut_zero]
  apply SemidirectProduct.ext
  · exact hleft
  · exact hright.trans (SemidirectProduct.right_inl _).symm

/-- Step 3: every regular subgroup contains `Z = ⟨p e₁⟩`. -/
theorem inl_mulP_mem (hp : 3 < p) {H : Subgroup (Hol (Cp2xCp p))} (hreg : IsRegular H)
    (z : ZMod p) : (SemidirectProduct.inl (ofAdd (mulP p z), 1) : Hol (Cp2xCp p)) ∈ H := by
  obtain ⟨h, hh, -⟩ := hreg 1 (ofAdd 1, 1)
  have hleft : (h : Hol (Cp2xCp p)).left = (ofAdd 1, 1) := by
    simpa [holAct] using hh
  obtain ⟨A, B, C, hABC⟩ := exists_right_eq_sylAut p hreg h.property
  have hpow : (h : Hol (Cp2xCp p)) ^ p =
      SemidirectProduct.inl ((h : Hol (Cp2xCp p)).left ^ p) :=
    hol_cp2xCp_pow_p p hp hABC
  have hgen : (SemidirectProduct.inl (ofAdd (mulP p 1), 1) : Hol (Cp2xCp p)) ∈ H := by
    have hmem : (h : Hol (Cp2xCp p)) ^ p ∈ H := H.pow_mem h.property p
    rw [hpow, hleft, cp2xCp_pow_p] at hmem
    have hp1 : mulP p 1 = (p : ZMod (p ^ 2)) := by
      simpa using mulP_redP p (1 : ZMod (p ^ 2))
    rwa [← hp1, toAdd_ofAdd, mul_one] at hmem
  have hz : mulP p z = (z.val : ZMod (p ^ 2)) * mulP p 1 := by
    calc
      mulP p z = mulP p (z.val : ZMod p) := by rw [ZMod.natCast_zmod_val]
      _ = mulP p (z.val • (1 : ZMod p)) := by rw [nsmul_one]
      _ = z.val • mulP p 1 := map_nsmul _ _ _
      _ = (z.val : ZMod (p ^ 2)) * mulP p 1 := nsmul_eq_mul _ _
  have hpowz :
      ((SemidirectProduct.inl (ofAdd (mulP p 1), 1) : Hol (Cp2xCp p)) ^ z.val) =
        SemidirectProduct.inl (ofAdd (mulP p z), 1) := by
    rw [← map_pow]
    congr 1
    apply Prod.ext
    · apply toAdd.injective
      simp [toAdd_pow, nsmul_eq_mul, hz]
    · simp
  exact hpowz ▸ H.pow_mem hgen z.val

/-- Step 3: in a regular subgroup the right component depends only on the class in `V`. -/
theorem right_eq_of_redP_eq (hp : 3 < p) {H : Subgroup (Hol (Cp2xCp p))} (hreg : IsRegular H)
    {g h : Hol (Cp2xCp p)} (hg : g ∈ H) (hh : h ∈ H)
    (h1 : redP p (toAdd g.left.1) = redP p (toAdd h.left.1)) (h2 : g.left.2 = h.left.2) :
    g.right = h.right := by
  obtain ⟨z, hz⟩ := exists_mulP_of_redP_eq_zero p (x := toAdd g.left.1 - toAdd h.left.1) <| by
    simp [h1]
  let w : Hol (Cp2xCp p) := SemidirectProduct.inl (ofAdd (mulP p z), 1)
  have hw : w ∈ H := inl_mulP_mem p hp hreg z
  have hwh : w * h ∈ H := H.mul_mem hw hh
  have hleft : (w * h).left = g.left := by
    apply Prod.ext
    · apply toAdd.injective
      simp only [w, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, MonoidHom.id_apply, MulAut.one_apply, Prod.fst_mul,
        toAdd_mul, toAdd_ofAdd]
      rw [hz]
      abel
    · simp [w, SemidirectProduct.mul_left, h2]
  have hinj := ((isRegular_iff_bijective H).mp hreg).1
  have heq : (⟨g, hg⟩ : H) = ⟨w * h, hwh⟩ :=
    hinj <| by
      change holAct g 1 = holAct (w * h) 1
      simp [holAct, hleft]
  simpa [w] using congrArg (fun x : H => (x : Hol (Cp2xCp p)).right) heq

end SkewBraces.OrderP3
