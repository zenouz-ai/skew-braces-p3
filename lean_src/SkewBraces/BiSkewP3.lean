import SkewBraces.TheoremB

set_option linter.style.header false

/-!
# Bi-skew braces of order `p³`, and the annihilator

* `annihilator_eq_center`: if the two groups of a skew brace of order `p³` are not isomorphic, its annihilator is the
  centre of the non-abelian group (Lemma `lem:Zann`).
* `isBiSkew_twist_iff`: changing the addition by a form keeps the property of being bi-skew.
* `isBiSkew_cp2xCp_iff`, `isBiSkew_famOne_iff`: the skew brace with parameters `(a, b, c, s, t)` is bi-skew exactly
  when `b s = 0` (Remark `rem:biskew`).
-/

open SkewBraces.OrderP3 Multiplicative

noncomputable section
namespace SkewBraces
namespace SkewBrace

variable {p : ℕ} [Fact p.Prime] {B : Type*} [Group B] {S : SkewBrace B}

/-- For the brace of a regular subgroup `H`, an element `[v, α]` of `H` gives `λ_v = α`. -/
theorem lambdaAut_braceOfRegular {N : Type*} [Group N] {H : Subgroup (Hol N)} (hH : IsRegular H) {v : N}
    {α : MulAut N} (h : (⟨v, α⟩ : Hol N) ∈ H) : (braceOfRegular H hH).lambdaAut v = α := by
  have h1 := holEmbedding_braceOfRegular H hH v
  rw [transporter_eq_of_holAct H hH h (by simp [holAct])] at h1
  exact congrArg SemidirectProduct.right h1

/-! ### The annihilator -/

/-- Lemma `lem:Zann`: the annihilator is the centre of the non-abelian group. -/
theorem annihilator_eq_center [Finite B] (hp : 3 < p) (hB : Nat.card B = p ^ 3)
    (hne : IsEmpty (CircElem S ≃* B)) :
    ((¬ ∀ a b : B, a * b = b * a) → S.annihilator = Subgroup.center B) ∧
      ((¬ ∀ a b : CircElem S, a * b = b * a) →
        circSubgroup S.annihilator le_rfl = Subgroup.center (CircElem S)) := by
  obtain ⟨ω, hω, -⟩ := existsUnique_isDual hp hB hne
  have hnt : S.annihilator ≠ ⊥ := fun h => by
    -- Otherwise the dual form is trivial, and the two additions are the same.
    have h1 (u v : Twist ω) : (u * v).val = u.val * v.val := by
      have h0 := ω.mem_annihilator u.val v.val
      rw [h, Subgroup.mem_bot] at h0
      rw [Twist.val_mul, h0, mul_one]
    have h2 : (∀ u v : Twist ω, u * v = v * u) ↔ ∀ a b : B, a * b = b * a :=
      ⟨fun hc a b => by simpa only [h1] using congrArg Twist.val (hc ⟨a⟩ ⟨b⟩),
        fun hc u v => Twist.ext (by rw [h1, h1, hc])⟩
    exact iff_not_self (h2.symm.trans
      (hω.comm_iff (IsPGroup.of_card hB) (odd_p3 hp hB) (oneComm_p3 hp hB hne)).1)
  have hcard : p ≤ Nat.card S.annihilator := by
    have : Nontrivial S.annihilator := (Subgroup.nontrivial_iff_ne_bot _).mpr hnt
    obtain ⟨n, hn, h⟩ := ((IsPGroup.of_card hB).to_subgroup S.annihilator).nontrivial_iff_card.mp this
    exact h ▸ Nat.le_self_pow hn.ne' p
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact Subgroup.eq_of_le_of_card_ge (fun _ h => h.1) ((card_center_eq_prime p hB hc).trans_le hcard)
  · refine Subgroup.eq_of_le_of_card_ge (circSubgroup_le_center le_rfl) ?_
    rw [card_circSubgroup, card_center_eq_prime p ((card_circElem S).trans hB) hc]
    exact hcard

/-! ### Bi-skew braces -/

/-- `B^ω` is bi-skew exactly when `B` is. In particular this holds for a skew brace and its dual. -/
theorem isBiSkew_twist_iff (ω : TwistForm S) : (twist ω).IsBiSkew ↔ S.IsBiSkew := by
  have hl (u : Twist ω) (x : B) : (twist ω).lambdaAut u ⟨x⟩ = ⟨S.lambdaAut u.val x⟩ :=
    Twist.ext (lambdaFun_twist ω u ⟨x⟩)
  have key (a b x : B) : (twist ω).lambdaAut (⟨a⟩ * ⟨b⟩) ⟨x⟩ = ⟨S.lambdaAut (a * b) x⟩ := by
    rw [hl, Twist.val_mul, lambdaAut_mul_ann (ω.mem_annihilator a b)]
  rw [isBiSkew_iff, isBiSkew_iff]
  constructor
  · intro h a b
    ext x
    have := DFunLike.congr_fun (h ⟨a⟩ ⟨b⟩) ⟨x⟩
    rw [key, MulAut.mul_apply, hl, hl] at this
    exact congrArg Twist.val this
  · rintro h ⟨a⟩ ⟨b⟩
    refine MulEquiv.ext fun ⟨x⟩ => ?_
    rw [key, MulAut.mul_apply, hl, hl, h a b]
    rfl

/-- Remark `rem:biskew` for `C_{p²} × C_p`. -/
theorem isBiSkew_cp2xCp_iff (hp : 2 < p) (q : Cp2xCpParam p) :
    (braceOfRegular _ (cp2xCpSubgroup_isRegular p hp q)).IsBiSkew ↔ q.val.2.1 * q.val.2.2.2.1 = 0 := by
  have hl (v : Cp2xCp p) := lambdaAut_braceOfRegular (cp2xCpSubgroup_isRegular p hp q)
    ((mem_cp2xCpSubgroup p hp q ⟨v, cp2xCpLam p q (redP p (toAdd v.1)) (toAdd v.2)⟩).mpr rfl)
  have hbt : q.val.2.1 * q.val.2.2.2.2 = 0 := q.property
  rw [isBiSkew_iff]
  constructor
  · intro h
    have h1 := h (ofAdd 1, 1) (ofAdd 1, 1)
    rw [hl, hl, cp2xCpLam_mul p hp] at h1
    have h2 := @sylAut_injective p _ (_, _, _) (_, _, _) h1
    simp only [Prod.mk.injEq] at h2
    simpa [mul_comm] using h2.1
  · intro h u v
    rw [hl, hl, hl, cp2xCpLam_mul p hp]
    simp only [cp2xCpLam, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add]
    congr 1
    · linear_combination (-(redP p (toAdd u.1) * redP p (toAdd v.1))) * h
    · ring
    · linear_combination (-(redP p (toAdd u.1) * redP p (toAdd v.1))) * hbt

/-- Remark `rem:biskew` for `C_p³`, family (I). -/
theorem isBiSkew_famOne_iff (hp : 2 < p) (q : Cp2xCpParam p) :
    (braceOfRegular _ (famOne_isRegular p hp q)).IsBiSkew ↔ q.val.2.1 * q.val.2.2.2.1 = 0 := by
  have hl (z x y : ZMod p) := lambdaAut_braceOfRegular (famOne_isRegular p hp q)
    ((mem_famOne p hp q z x y _).mpr rfl)
  have h2 := two_ne_zero_zmod p hp
  rw [isBiSkew_iff]
  rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
  change b * t = 0 at hbt
  change _ ↔ b * s = 0
  constructor
  · intro h
    have h1 := h (pt p 0 1 0) (pt p 0 1 0)
    rw [pt_mul, hl, hl, triAut_mul, triAut_inj] at h1
    have h3 := h1.1
    simp only [lamOne] at h3
    field_simp at h3
    refine (mul_eq_zero.mp (?_ : (2 : ZMod p) * (b * s) = 0)).resolve_left h2
    linear_combination -h3
  · intro h u v
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
    obtain ⟨z', x', y', rfl⟩ := exists_eq_pt p v
    rw [pt_mul, hl, hl, hl, triAut_mul, triAut_inj]
    simp only [lamOne]
    refine ⟨?_, by ring, by ring⟩
    field_simp
    linear_combination (-2 * x * x') * h - 2 * x * y' * hbt

end SkewBrace
end SkewBraces
