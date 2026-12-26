import SkewBraces.DualClasses
import SkewBraces.TheoremA

set_option linter.style.header false

/-!
# Theorem B: symmetry of the skew brace tables at order `p³`

For `p > 3`, every skew brace of order `p³` whose two groups are not isomorphic has a unique dual form.
It exchanges the two groups. The general part is in `TwistDual.lean` and `DualClasses.lean`. Here we show that
exactly one of the two groups is abelian and that a dual form exists.
-/

open scoped commutatorElement
open SkewBraces.OrderP3 Multiplicative

noncomputable section
namespace SkewBraces
namespace SkewBrace

variable {B : Type*} [Group B] {S : SkewBrace B}

/-! ### The types of the two groups -/

private theorem isComm_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (∀ a b : G, a * b = b * a) ↔ (∀ a b : H, a * b = b * a) :=
  ⟨fun h a b => by simpa using congrArg e (h (e.symm a) (e.symm b)),
   fun h a b => e.injective (by simpa [map_mul] using h (e a) (e b))⟩
private theorem pow_p_iff {G H : Type*} [Group G] [Group H] {p : ℕ} (e : G ≃* H) :
    (∀ x : G, x ^ p = 1) ↔ (∀ x : H, x ^ p = 1) :=
  ⟨fun h x => by simpa [map_pow] using congrArg e (h (e.symm x)),
   fun h x => e.injective (by simpa [map_pow] using h (e x))⟩

/-- The type that the duality pairs with a given type: the other group of the same exponent. -/
private def _root_.SkewBraces.OrderP3.P3Type.dual : P3Type → P3Type
  | .cp3 => .cp3 | .cpCubed => .m1 | .m1 => .cpCubed | .cp2xCp => .m2 | .m2 => .cp2xCp

theorem isType_inv {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type*} [Group G] {t : P3Type}
    (h : t.IsType p G) (ht : t ≠ .cp3) : ((∀ a b : G, a * b = b * a) ↔ t = .cp2xCp ∨ t = .cpCubed) ∧
      ((∀ x : G, x ^ p = 1) ↔ t = .cpCubed ∨ t = .m1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : (p : ZMod (p ^ 2)) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (Fact.out : p.Prime).pos ((ZMod.natCast_eq_zero_iff _ _).mp h)
    nlinarith
  cases t <;> obtain ⟨e⟩ := h <;> rw [isComm_iff e, pow_p_iff e] <;> simp only [reduceCtorEq, or_false,
    or_true, or_self, iff_true, iff_false]
  · exact (ht rfl).elim
  · exact ⟨mul_comm, fun h => hp0 <| by
      simpa [cp2xCp_pow_p] using congrArg (fun g : Cp2xCp p => toAdd g.1) (h (ofAdd 1, 1))⟩
  · exact ⟨mul_comm, fun _ => by ext <;> simp [toAdd_pow, nsmul_eq_mul]⟩
  · exact ⟨m1_not_comm p, m1_pow_prime p hp⟩
  · refine ⟨m2_not_comm p, fun h => hp0 ?_⟩
    have h1 := congrArg (fun g : M2 p => toAdd g.left) (h (SemidirectProduct.inl (ofAdd 1)))
    rw [← map_pow SemidirectProduct.inl, SemidirectProduct.left_inl] at h1
    simpa [toAdd_pow, nsmul_eq_mul] using h1

private theorem mulEquiv_of_isType {p : ℕ} [Fact p.Prime] {G H : Type*} [Group G] [Group H] {t : P3Type}
    (hG : t.IsType p G) (hH : t.IsType p H) : Nonempty (G ≃* H) := by
  cases t <;> obtain ⟨e⟩ := hG <;> obtain ⟨f⟩ := hH <;> exact ⟨e.trans f.symm⟩

/-- Theorem A shows which pairs of groups occur. -/
private theorem types_of_nonIso {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p)
    (hB : Nat.card B = p ^ 3) (hne : IsEmpty (CircElem S ≃* B)) :
    ∃ t : P3Type, t ≠ .cp3 ∧ t.IsType p B ∧ t.dual.IsType p (CircElem S) := by
  obtain ⟨s, t, hs, ht, heT, -⟩ := main_table hp (CircElem S) B ((card_circElem S).trans hB) hB
  have hs' := (hs s).mpr rfl
  have ht' := (ht t).mpr rfl
  have hst : s ≠ t := by
    rintro rfl
    exact hne.elim (mulEquiv_of_isType hs' ht').some
  have hne0 : eTilde (CircElem S) B ≠ 0 := by
    have : Nonempty (BraceIsoClasses (CircElem S) B) := ⟨Quotient.mk _ ⟨S, ⟨MulEquiv.refl _⟩⟩⟩
    rw [eTilde_eq_card_braceIsoClasses]
    exact Nat.card_pos.ne'
  rw [heT] at hne0
  obtain ⟨ht3, rfl⟩ : t ≠ .cp3 ∧ s = t.dual := by
    cases s <;> cases t <;> simp_all [skewBraceTable, P3Type.dual]
  exact ⟨t, ht3, ht', hs'⟩

section
variable {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p) (hB : Nat.card B = p ^ 3)
  (hne : IsEmpty (CircElem S ≃* B))

include hp hB hne in
theorem oneComm_p3 : S.OneComm := by
  obtain ⟨t, ht, hBt, hC⟩ := types_of_nonIso hp hB hne
  have ht' : t.dual ≠ .cp3 := by cases t <;> simp_all [P3Type.dual]
  rw [OneComm, (isType_inv (by omega) hBt ht).1, (isType_inv (by omega) hC ht').1]
  cases t <;> simp_all [P3Type.dual]

include hp in
theorem odd_p3 {G : Type*} (hG : Nat.card G = p ^ 3) : Odd (Nat.card G) := by
  rw [hG]; exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow

/-! ### Existence of the dual form -/

/-- Existence if `(B, ⊕)` is abelian, from a subgroup `T` of order `p` of the annihilator that contains all `p`-th
powers: `T` is the centre of `(B, ⊙)`, because that has order `p` too. -/
private theorem exists_isDual_of_subgroup {N : Type*} [CommGroup N] [Finite N] {S : SkewBrace N}
    (hp : 3 < p) (hN : Nat.card N = p ^ 3) (hnc : ¬ ∀ a b : CircElem S, a * b = b * a) {T : Subgroup N}
    (hT : Nat.card T = p) (hTA : T ≤ S.annihilator) (hpow : ∀ x : N, x ^ p ∈ T) : ∃ ω : TwistForm S, ω.IsDual := by
  have hC : Nat.card (CircElem S) = p ^ 3 := (card_circElem S).trans hN
  have hcen : circSubgroup T hTA = Subgroup.center (CircElem S) := Subgroup.eq_of_le_of_card_ge
    (circSubgroup_le_center hTA) (by rw [card_circSubgroup, hT, card_center_eq_prime p hC hnc])
  have hindex : T.index = p ^ 2 := Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos <| by
    rw [← hT, T.index_mul_card, hN, hT]; ring
  obtain ⟨ω, -, -, hω⟩ := exists_twist_circ_comm (S := S) (IsPGroup.of_card hN) (odd_p3 hp hN) mul_comm hindex hpow
    (fun x z hz => by rw [← S.lambdaAut_apply, (hTA hz).2.2]; exact hz)
    (fun z hz a => (congrArg CircElem.val
      (Subgroup.mem_center_iff.mp (circSubgroup_le_center hTA (x := ⟨z⟩) hz) ⟨a⟩)).symm)
    hT le_rfl hTA fun a b => show ⁅(⟨a⟩ : CircElem S), ⟨b⟩⁆ ∈ circSubgroup T hTA from
      hcen ▸ commutator_mem_center p hC _ _
  exact ⟨ω, fun h => (h mul_comm).elim, fun _ => circ_comm_iff.mpr hω⟩

/-- Additive group `C_p³`: `T` is a line that is fixed by the regular subgroup of `B`. -/
private theorem exists_isDual_CpCubed (hp : 3 < p) (S : SkewBrace (CpCubed p))
    (hnc : ¬ ∀ a b : CircElem S, a * b = b * a) : ∃ ω : TwistForm S, ω.IsDual := by
  have hp2 : 2 < p := by omega
  obtain ⟨L, hL, hfix⟩ := exists_fixesLine p hp2 S.isRegular_toSubgroup
  refine exists_isDual_of_subgroup hp (card_CpCubed p) hnc hL (fun l hl => ?_) fun x => ?_
  · obtain ⟨a, ha⟩ := (SkewBrace.mem_toSubgroup S).mp (hfix l hl).1
    have hal : a = l := by simpa using congrArg SemidirectProduct.left ha
    exact ⟨Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _,
      by simpa [hal] using congrArg SemidirectProduct.right ha,
      fun x => (hfix l hl).2 (S.holEmbedding x) ⟨x, rfl⟩⟩
  · rw [(isType_inv hp2 (t := .cpCubed) ⟨MulEquiv.refl _⟩ (by decide)).2.mpr (.inl rfl) x]
    exact one_mem _

/-- Additive group `C_{p²} × C_p`: `T` is the group of `p`-th powers. -/
private theorem exists_isDual_Cp2xCp (hp : 3 < p) (S : SkewBrace (Cp2xCp p))
    (hnc : ¬ ∀ a b : CircElem S, a * b = b * a) : ∃ ω : TwistForm S, ω.IsDual := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let T := (powMonoidHom p : Cp2xCp p →* Cp2xCp p).range
  have hpow : ∀ y : Cp2xCp p, y ^ p = (ofAdd (mulP p (redP p (toAdd y.1))), 1) := fun y => by
    rw [cp2xCp_pow_p, mulP_redP]
  have hT : Nat.card T = p := by
    let g : ZMod p → T := fun z => ⟨(ofAdd (mulP p z), 1),
      ⟨(ofAdd (z.val : ZMod (p ^ 2)), 1), (hpow _).trans (by simp [redP])⟩⟩
    have hg : Function.Bijective g :=
      ⟨fun _ _ h => mulP_injective p (by simpa [g] using congrArg (fun x => toAdd x.val.1) h),
        fun ⟨x, y, hy⟩ => ⟨redP p (toAdd y.1), Subtype.ext ((hpow y).symm.trans hy)⟩⟩
    rw [Nat.card_congr (Equiv.ofBijective g hg).symm, Nat.card_zmod]
  have hfix : ∀ t ∈ T, ∀ x, S.lambdaFun x t = t := fun t ht x =>
    lambdaFun_eq_self_of_card (IsPGroup.of_card (card_Cp2xCp p)) T hT
      (fun x _ ⟨y, hy⟩ => ⟨S.lambdaAut x y, by rw [← hy]; exact (map_pow (S.lambdaAut x) y p).symm⟩) ht x
  refine exists_isDual_of_subgroup hp (card_Cp2xCp p) hnc hT ?_ fun x => ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := (SkewBrace.mem_toSubgroup S).mp
    (inl_mulP_mem p hp S.isRegular_toSubgroup (redP p (toAdd y.1)))
  have hae : a = y ^ p := by simpa [hpow] using congrArg SemidirectProduct.left ha
  exact ⟨Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _,
    by simpa [hae] using congrArg SemidirectProduct.right ha, hfix _ ⟨y, rfl⟩⟩

include hp hB hne in
private theorem exists_isDual : ∃ ω : TwistForm S, ω.IsDual := by
  have hodd := odd_p3 hp hB
  -- It is enough to find a dual form after an isomorphism of the additive group.
  have key : ∀ {N : Type} [Group N] (e : B ≃* N),
      ((¬ ∀ a b : CircElem (S.transport e), a * b = b * a) → ∃ ω : TwistForm (S.transport e), ω.IsDual) →
      (¬ ∀ a b : CircElem S, a * b = b * a) → ∃ ω : TwistForm S, ω.IsDual := fun e h hnc => by
    let i := S.transportIso e
    obtain ⟨ω, hω⟩ := h fun hc => hnc (mul_comm_of_surjective i.symm.circEquiv.surjective i.symm.circEquiv.map_mul hc)
    exact ⟨_, hω.map i.symm.toEquiv i.symm.isBraceMap⟩
  by_cases hc : ∀ a b : CircElem S, a * b = b * a
  · -- `(B, ⊕)` is not abelian. Its centre has order `p`, so all `λ_a` fix it.
    have hncB : ¬ ∀ a b : B, a * b = b * a := fun h => (oneComm_p3 hp hB hne).mp h hc
    refine ⟨_, commForm_isDual (fun a b => ?_) hodd hc⟩
    have hz := commutator_mem_center p hB a b
    refine mem_annihilator_of_central hz (lambdaFun_eq_self_of_card (IsPGroup.of_card hB) _
      (card_center_eq_prime p hB hncB) (fun x t ht => ?_) hz) (circ_comm_iff.mp hc _)
    have := Subgroup.mem_map_of_mem (S.lambdaAut x).toMonoidHom ht
    rwa [Subgroup.characteristic_iff_map_eq.mp inferInstance (S.lambdaAut x)] at this
  · obtain ⟨t, ht, hBt, -⟩ := types_of_nonIso hp hB hne
    have hcB := (isType_inv (by omega) hBt ht).1.mp ((oneComm_p3 hp hB hne).mpr hc)
    rcases hcB with rfl | rfl <;> obtain ⟨e⟩ := hBt
    · exact key e (exists_isDual_Cp2xCp hp _) hc
    · exact key e (exists_isDual_CpCubed hp _) hc

include hp hB hne

/-- Proposition 8.3: a skew brace of order `p³` with two non-isomorphic groups has a unique dual
form. -/
theorem existsUnique_isDual : ∃! ω : TwistForm S, ω.IsDual := by
  obtain ⟨ω, hω⟩ := exists_isDual hp hB hne
  exact ⟨ω, hω, fun _ h => h.unique (IsPGroup.of_card hB) (odd_p3 hp hB) (oneComm_p3 hp hB hne) hω⟩

/-- The two groups change places in the dual. -/
theorem TwistForm.IsDual.exchange {ω : TwistForm S} (hω : ω.IsDual) :
    Nonempty (Twist ω ≃* CircElem S) ∧ Nonempty (CircElem (twist ω) ≃* B) := by
  have hT : Nat.card (Twist ω) = p ^ 3 := (card_twistElem ω).trans hB
  have hS := oneComm_p3 hp hB hne
  have hcommT := (hω.comm_iff (IsPGroup.of_card hB) (odd_p3 hp hB) hS).1
  have hneT : IsEmpty (CircElem (twist ω) ≃* Twist ω) := ⟨fun e => by
    have h := hω.oneComm (IsPGroup.of_card hB) (odd_p3 hp hB) hS
    rw [OneComm, isComm_iff e] at h; exact iff_not_self h⟩
  have hexpT : (∀ x : Twist ω, x ^ p = 1) ↔ (∀ x : B, x ^ p = 1) :=
    ⟨fun h x => by have h1 := congrArg Twist.val (h ⟨x⟩); rw [twist_pow_val] at h1; exact h1,
     fun h x => Twist.ext (by rw [twist_pow_val]; exact h x.val)⟩
  obtain ⟨t, ht, hBt, hC⟩ := types_of_nonIso hp hB hne
  obtain ⟨u, hu, hTu, hTC⟩ := types_of_nonIso hp hT hneT
  rw [(isType_inv (by omega) hTu hu).1, (isType_inv (by omega) hBt ht).1] at hcommT
  rw [(isType_inv (by omega) hTu hu).2, (isType_inv (by omega) hBt ht).2] at hexpT
  obtain ⟨rfl, htu⟩ : u = t.dual ∧ u.dual = t := by
    cases t <;> cases u <;> simp_all [P3Type.dual]
  exact ⟨mulEquiv_of_isType hTu hC, mulEquiv_of_isType (htu ▸ hTC) hBt⟩

/-- The dual of the dual is `S`, by the identity map. -/
theorem TwistForm.IsDual.dual_dual {ω : TwistForm S} (hω : ω.IsDual)
    {ω' : TwistForm (twist ω)} (hω' : ω'.IsDual) :
    ∃ e : BraceIso S (twist ω'), ∀ a, (e.toFun a).val.val = a :=
  hω.exists_braceIso (IsPGroup.of_card hB) (odd_p3 hp hB) (oneComm_p3 hp hB hne) hω'

/-- A bijection is an isomorphism of skew braces iff it is one of the duals (`Aut(B̂) = Aut(B)`). -/
theorem TwistForm.IsDual.isBraceMap_iff {ω : TwistForm S} (hω : ω.IsDual) {C : Type*} [Group C]
    {T : SkewBrace C} (hneT : IsEmpty (CircElem T ≃* C)) {ω' : TwistForm T} (hω' : ω'.IsDual)
    (f : B ≃ C) :
    IsBraceMap S T f ↔ IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩) :=
  have : Finite C := Finite.of_equiv B f
  hω.isBraceMap_twist_iff (IsPGroup.of_card hB) (odd_p3 hp hB) (oneComm_p3 hp hB hne)
    (oneComm_p3 hp ((Nat.card_congr f).symm.trans hB) hneT) hω' f

end
end SkewBrace

/-! ### Theorem B: duality on isomorphism classes -/

theorem hasDuals_p3 {p : ℕ} [Fact p.Prime] (hp : 3 < p) {G N : Type*} [Group G] [Group N] [Finite N]
    (hN : Nat.card N = p ^ 3) (hne : IsEmpty (G ≃* N)) : HasDuals G N := fun S => by
  obtain ⟨e⟩ := S.2
  have h : IsEmpty (CircElem S.val ≃* N) := ⟨fun i => hne.false (e.symm.trans i)⟩
  obtain ⟨ω, hω, -⟩ := SkewBrace.existsUnique_isDual hp hN h
  exact ⟨ω, hω, (hω.exchange hp hN h).1.map (·.trans e), (hω.exchange hp hN h).2⟩

/-- **Theorem B.** For `p > 3` and non-isomorphic groups `G`, `N` of order `p³`, duality is a
bijection from isomorphism classes of `G`-skew braces of type `N` to `N`-skew braces of type `G`. -/
theorem exists_braceIsoClasses_equiv {p : ℕ} [Fact p.Prime] (hp : 3 < p) (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N] (hG : Nat.card G = p ^ 3) (hN : Nat.card N = p ^ 3)
    (hne : IsEmpty (G ≃* N)) :
    ∃ Φ : BraceIsoClasses G N ≃ BraceIsoClasses N G, ∀ S T,
      Φ (Quotient.mk _ S) = Quotient.mk _ T ↔
        ∃ ω : SkewBrace.TwistForm S.val, ω.IsDual ∧
          Nonempty (BraceIso (SkewBrace.twist ω) T.val) := by
  have hne' : IsEmpty (N ≃* G) := ⟨fun e => hne.false e.symm⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_equiv_of_hasDuals (IsPGroup.of_card hG) (IsPGroup.of_card hN)
    (SkewBrace.odd_p3 hp hG) (SkewBrace.odd_p3 hp hN)
    (fun S => SkewBrace.oneComm_p3 hp hN ⟨fun e => hne.false (S.2.some.symm.trans e)⟩)
    (fun S => SkewBrace.oneComm_p3 hp hG ⟨fun e => hne'.false (S.2.some.symm.trans e)⟩)
    (hasDuals_p3 hp hN hne) (hasDuals_p3 hp hG hne')
  exact ⟨Φ, hΦ⟩

end SkewBraces
