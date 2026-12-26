import SkewBraces.TwistDual

/-!
# The duality on isomorphism classes

Let `G` and `N` be finite groups of odd prime power order. Suppose that exactly one of the two groups of every skew
brace that we consider is abelian. Suppose also that every skew brace with groups `(B, ⊙) ≅ G`, `(B, ⊕) ≅ N` has a dual form that exchanges the two groups, and the same with `G` and `N`
exchanged. Then the duality is a bijection of isomorphism classes that preserves the number of automorphisms
(`exists_equiv_of_hasDuals`). This gives both symmetries (`eTilde_eq_of_hasDuals`, `hgsCount_eq_of_hasDuals`).
-/

noncomputable section
namespace SkewBraces

/-! ### Isomorphisms of skew braces and the number of regular subgroups -/

section Counting

variable {B C D E : Type*} [Group B] [Group C] [Group D] [Group E]
  {S : SkewBrace B} {T : SkewBrace C} {U : SkewBrace D} {V : SkewBrace E}

/-- The underlying bijection of an isomorphism. -/
def BraceIso.toEquiv (e : BraceIso S T) : B ≃ C := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

theorem BraceIso.surjective (e : BraceIso S T) : Function.Surjective e.toFun := e.toEquiv.surjective

theorem BraceIso.ext_toFun {e e' : BraceIso S T} (h : ∀ a, e.toFun a = e'.toFun a) : e = e' := by
  have hinv : e.invFun = e'.invFun := funext fun c => e'.toEquiv.injective <| by
    change e'.toFun (e.invFun c) = e'.toFun (e'.invFun c)
    rw [e'.right_inv, ← h, e.right_inv]
  obtain ⟨⟨f, _, _⟩, g, _, _⟩ := e
  obtain ⟨⟨f', _, _⟩, g', _, _⟩ := e'
  obtain rfl : f = f' := funext h
  obtain rfl : g = g' := hinv
  rfl

theorem BraceIso.map_lambda (e : BraceIso S T) (a b : B) :
    e.toFun (S.lambdaFun a b) = T.lambdaFun (e.toFun a) (e.toFun b) := by
  have h := e.map_mul' a (S.lambdaFun a b)
  rw [S.lambdaFun_apply, mul_inv_cancel_left, e.map_circ'] at h
  rw [T.lambdaFun_apply, h, S.lambdaFun_apply, inv_mul_cancel_left]

/-- Isomorphisms `S → T` correspond to isomorphisms `U → V` if `S ≅ U` and `T ≅ V`. -/
def BraceIso.congr (e : BraceIso S U) (f : BraceIso T V) : BraceIso S T ≃ BraceIso U V where
  toFun g := e.symm.trans (g.trans f)
  invFun g := e.trans (g.trans f.symm)
  left_inv g := BraceIso.ext_toFun fun a => by
    change f.invFun (f.toFun (g.toFun (e.invFun (e.toFun a)))) = _
    rw [f.left_inv, e.left_inv]
  right_inv g := BraceIso.ext_toFun fun a => by
    change f.toFun (f.invFun (g.toFun (e.toFun (e.invFun a)))) = _
    rw [f.right_inv, e.right_inv]

/-- An isomorphism of skew braces is a bijection that preserves both operations. -/
def braceIsoEquiv (S : SkewBrace B) (T : SkewBrace C) :
    BraceIso S T ≃ {f : B ≃ C // SkewBrace.IsBraceMap S T f} where
  toFun e := ⟨e.toEquiv, e.map_mul', e.map_circ'⟩
  invFun f := ⟨⟨f.val, f.2.1, f.2.2⟩, f.val.symm, f.val.left_inv, f.val.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An isomorphism of skew braces is an isomorphism of the second groups. -/
def BraceIso.circEquiv (e : BraceIso S T) : CircElem S ≃* CircElem T :=
  MulEquiv.mk ⟨fun x => ⟨e.toFun x.val⟩, fun y => ⟨e.invFun y.val⟩,
    fun x => CircElem.ext (e.left_inv x.val), fun y => CircElem.ext (e.right_inv y.val)⟩
    fun x y => CircElem.ext (e.map_circ' x.val y.val)

variable (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]

instance : Finite (GSkewBrace G N) :=
  have : Finite (RegSub G N) := Finite.of_injective Subtype.val Subtype.val_injective
  Finite.of_equiv _ (regSubEquivGSkewBrace G N)

variable {G N}

instance finite_braceIso {S T : SkewBrace N} : Finite (BraceIso S T) :=
  Finite.of_injective BraceIso.toMulAut fun _ _ h =>
    BraceIso.ext_toFun fun a => DFunLike.congr_fun h a

omit [Finite G] [Finite N] in
/-- Orbit–stabiliser: the skew braces on `N` isomorphic to `S` are the transports of `S` by automorphisms of `N`,
and their number is `|Aut N| / |Aut S|`. -/
theorem card_fiber_mul_card_braceIso (S : GSkewBrace G N) :
    Nat.card {T : GSkewBrace G N // (Quotient.mk _ T : BraceIsoClasses G N) = Quotient.mk _ S} *
      Nat.card (BraceIso S.val S.val) = Nat.card (MulAut N) := by
  let X := {T : GSkewBrace G N // (Quotient.mk _ T : BraceIsoClasses G N) = Quotient.mk _ S}
  let F : (Σ T : X, BraceIso S.val T.val.val) → MulAut N := fun x => x.2.toMulAut
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨⟨T, hT⟩, hTS⟩, e⟩ ⟨⟨⟨T', hT'⟩, hTS'⟩, e'⟩ h
      have hee : ∀ a, e.toFun a = e'.toFun a := DFunLike.congr_fun h
      obtain rfl : T = T' := SkewBrace.ext_circ fun a b => by
        obtain ⟨a, rfl⟩ := e.surjective a
        obtain ⟨b, rfl⟩ := e.surjective b
        rw [← e.map_circ', hee, hee, hee, e'.map_circ']
      obtain rfl : e = e' := BraceIso.ext_toFun hee
      rfl
    · intro α
      let e := S.val.transportIso α
      exact ⟨⟨⟨⟨S.val.transport α, S.2.map fun i => e.circEquiv.symm.trans i⟩,
        Quotient.sound ⟨e.symm⟩⟩, e⟩, MulEquiv.ext fun _ => rfl⟩
  have hT : ∀ T : X, Nonempty (BraceIso S.val S.val ≃ BraceIso S.val T.val.val) := fun T => by
    obtain ⟨e⟩ := Quotient.exact T.2
    exact ⟨BraceIso.congr (BraceIso.refl _) e.symm⟩
  rw [← Nat.card_prod, ← Nat.card_congr (Equiv.ofBijective F hF)]
  exact Nat.card_congr ((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight fun T => (hT T).some))

/-- The weight `1 / |Aut S|` of an isomorphism class of skew braces. -/
def autWeight : BraceIsoClasses G N → ℚ :=
  Quotient.lift (fun S => (Nat.card (BraceIso S.val S.val) : ℚ)⁻¹) fun S T ⟨e⟩ => by
    rw [Nat.card_congr (BraceIso.congr e e)]

omit [Finite G] in
theorem autWeight_pos (q : BraceIsoClasses G N) : 0 < autWeight q := by
  induction q using Quotient.inductionOn with | h S => ?_
  have : Nonempty (BraceIso S.val S.val) := ⟨BraceIso.refl _⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

/-- `|Aut N| · e(G, N) = |Aut G| · |Aut N| · Σ 1 / |Aut S|`, a sum over the isomorphism classes of skew braces. -/
theorem card_mulAut_mul_hgsCount [Fintype (BraceIsoClasses G N)] :
    (Nat.card (MulAut N) : ℚ) * hgsCount G N =
      Nat.card (MulAut G) * Nat.card (MulAut N) * ∑ q : BraceIsoClasses G N, autWeight q := by
  have hN : (Nat.card (MulAut N) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hfib : ∀ q : BraceIsoClasses G N,
      (Nat.card {T : GSkewBrace G N // (Quotient.mk _ T : BraceIsoClasses G N) = q} : ℚ) =
        Nat.card (MulAut N) * autWeight q := fun q => by
    induction q using Quotient.inductionOn with | h S => ?_
    have : Nonempty (BraceIso S.val S.val) := ⟨BraceIso.refl _⟩
    have h0 : (Nat.card (BraceIso S.val S.val) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    change _ = _ * (Nat.card (BraceIso S.val S.val) : ℚ)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ h0]
    exact_mod_cast card_fiber_mul_card_braceIso S
  have hcard : (ePrime G N : ℚ) = ∑ q : BraceIsoClasses G N, Nat.card (MulAut N) * autWeight q := by
    rw [ePrime, Nat.card_congr (regSubEquivGSkewBrace G N),
      ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (braceIsoSetoid G N))), Nat.card_sigma]
    push_cast
    exact Finset.sum_congr rfl fun q _ => hfib q
  rw [hgsCount, hcard, ← Finset.mul_sum]
  field_simp

end Counting

/-! ### Pairs of dual skew braces -/

open SkewBrace

variable {p : ℕ} [Fact p.Prime] {B C D : Type*} [Group B] [Group C] [Group D]

/-- Isomorphisms `S → T` are the same as isomorphisms between the duals. -/
def SkewBrace.TwistForm.IsDual.braceIsoEquiv {S : SkewBrace B} {T : SkewBrace C} {ω : TwistForm S}
    (hω : ω.IsDual) [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B)) (hS : S.OneComm) (hT : T.OneComm)
    {ω' : TwistForm T} (hω' : ω'.IsDual) : BraceIso S T ≃ BraceIso (twist ω) (twist ω') :=
  let eS : B ≃ Twist ω := ⟨Twist.mk, Twist.val, fun _ => rfl, fun _ => rfl⟩
  let eT : C ≃ Twist ω' := ⟨Twist.mk, Twist.val, fun _ => rfl, fun _ => rfl⟩
  (SkewBraces.braceIsoEquiv _ _).trans (((eS.equivCongr eT).subtypeEquiv fun f =>
    hω.isBraceMap_twist_iff hB hodd hS hT hω' f).trans (SkewBraces.braceIsoEquiv _ _).symm)

/-- `T` is isomorphic to a dual of `S`. -/
def IsDualPair (S : SkewBrace B) (T : SkewBrace C) : Prop :=
  ∃ ω : TwistForm S, ω.IsDual ∧ Nonempty (BraceIso (twist ω) T)

theorem BraceIso.isBraceMap {S : SkewBrace B} {T : SkewBrace C} (e : BraceIso S T) : IsBraceMap S T e.toEquiv :=
  ⟨e.map_mul', e.map_circ'⟩

/-- If `T` is a dual of `S`, then `S` is a dual of `T`. -/
theorem IsDualPair.symm [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B)) {S : SkewBrace B}
    (hS : S.OneComm) {T : SkewBrace C} (h : IsDualPair S T) : IsDualPair T S := by
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  let ω' := ω.neg.map e.toEquiv e.isBraceMap
  have hm : IsBraceMap (twist ω.neg) (twist ω') (fun u => ⟨e.toEquiv u.val⟩) :=
    isBraceMap_twist e.isBraceMap (ω.neg.map_apply _ _)
  let i : BraceIso (twist ω.neg) (twist ω') := ⟨⟨_, hm.1, hm.2⟩, fun v => ⟨e.toEquiv.symm v.val⟩,
    fun u => Twist.ext (e.toEquiv.symm_apply_apply u.val), fun v => Twist.ext (e.toEquiv.apply_symm_apply v.val)⟩
  exact ⟨ω', (hω.neg hB hodd hS).map _ _, ⟨(ω.negIso.trans i).symm⟩⟩

/-- Isomorphisms between two skew braces are the same as isomorphisms between their duals. -/
theorem IsDualPair.nonempty_equiv {E : Type*} [Group E] [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B))
    {S : SkewBrace B} {S' : SkewBrace C} {T : SkewBrace D} {T' : SkewBrace E} (hS : S.OneComm) (hS' : S'.OneComm)
    (h : IsDualPair S T) (h' : IsDualPair S' T') : Nonempty (BraceIso S S' ≃ BraceIso T T') := by
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  obtain ⟨ω', hω', ⟨e'⟩⟩ := h'
  exact ⟨(hω.braceIsoEquiv hB hodd hS hS' hω').trans (BraceIso.congr e e')⟩

/-! ### The bijection -/

variable (G N : Type*) [Group G] [Group N]

/-- Every skew brace with groups `(B, ⊙) ≅ G` and `(B, ⊕) = N` has a dual form that exchanges the two groups. -/
def HasDuals : Prop := ∀ S : GSkewBrace G N, ∃ ω : TwistForm S.val, ω.IsDual ∧
  Nonempty (Twist ω ≃* G) ∧ Nonempty (CircElem (twist ω) ≃* N)

variable {G N}

theorem HasDuals.exists_isDualPair (h : HasDuals G N) (S : GSkewBrace G N) :
    ∃ T : GSkewBrace N G, IsDualPair S.val T.val := by
  obtain ⟨ω, hω, ⟨e⟩, hc⟩ := h S
  exact ⟨⟨(twist ω).transport e, hc.map fun i => ((twist ω).transportIso e).circEquiv.symm.trans i⟩,
    ω, hω, ⟨(twist ω).transportIso e⟩⟩

theorem oneComm_of_groups (hGN : (∀ a b : N, a * b = b * a) ↔ ¬ ∀ a b : G, a * b = b * a) (S : GSkewBrace G N) :
    S.val.OneComm := by
  obtain ⟨e⟩ := S.2
  refine hGN.trans (not_congr ⟨?_, ?_⟩)
  · exact mul_comm_of_surjective e.symm.surjective e.symm.map_mul
  · exact mul_comm_of_surjective e.surjective e.map_mul

/-- **The duality on isomorphism classes**: a bijection that preserves the number of automorphisms. -/
theorem exists_equiv_of_hasDuals [Finite G] [Finite N] (hG : IsPGroup p G) (hN : IsPGroup p N)
    (hoddG : Odd (Nat.card G)) (hoddN : Odd (Nat.card N))
    (h1 : ∀ S : GSkewBrace G N, S.val.OneComm) (h2 : ∀ S : GSkewBrace N G, S.val.OneComm)
    (h : HasDuals G N) (h' : HasDuals N G) :
    ∃ Φ : BraceIsoClasses G N ≃ BraceIsoClasses N G,
      (∀ S T, Φ (Quotient.mk _ S) = Quotient.mk _ T ↔ IsDualPair S.val T.val) ∧
        ∀ q, autWeight (Φ q) = autWeight q := by
  choose d hd using h.exists_isDualPair
  choose d' hd' using h'.exists_isDualPair
  let Φ : BraceIsoClasses G N → BraceIsoClasses N G := Quotient.map d fun S T ⟨e⟩ =>
    ((hd S).nonempty_equiv hN hoddN (h1 S) (h1 T) (hd T)).map fun i => i e
  let Ψ : BraceIsoClasses N G → BraceIsoClasses G N := Quotient.map d' fun S T ⟨e⟩ =>
    ((hd' S).nonempty_equiv hG hoddG (h2 S) (h2 T) (hd' T)).map fun i => i e
  refine ⟨⟨Φ, Ψ, fun q => ?_, fun q => ?_⟩, fun S T => ⟨fun hST => ?_, fun hST => ?_⟩, fun q => ?_⟩
  · induction q using Quotient.inductionOn with | h S => ?_
    exact Quotient.sound (((hd' (d S)).nonempty_equiv hG hoddG (h2 _) (h2 _)
      ((hd S).symm hN hoddN (h1 S))).map fun i => i (BraceIso.refl _))
  · induction q using Quotient.inductionOn with | h S => ?_
    exact Quotient.sound (((hd (d' S)).nonempty_equiv hN hoddN (h1 _) (h1 _)
      ((hd' S).symm hG hoddG (h2 S))).map fun i => i (BraceIso.refl _))
  · obtain ⟨e⟩ := Quotient.exact hST
    obtain ⟨ω, hω, ⟨i⟩⟩ := hd S
    exact ⟨ω, hω, ⟨i.trans e⟩⟩
  · exact Quotient.sound (((hd S).nonempty_equiv hN hoddN (h1 S) (h1 S) hST).map fun i => i (BraceIso.refl _))
  · induction q using Quotient.inductionOn with | h S => ?_
    obtain ⟨i⟩ := (hd S).nonempty_equiv hN hoddN (h1 S) (h1 S) (hd S)
    exact congrArg (fun n : ℕ => (n : ℚ)⁻¹) (Nat.card_congr i).symm

section Symmetry
variable [Finite G] [Finite N] (hG : IsPGroup p G) (hN : IsPGroup p N)
  (hoddG : Odd (Nat.card G)) (hoddN : Odd (Nat.card N))
  (h1 : ∀ S : GSkewBrace G N, S.val.OneComm) (h2 : ∀ S : GSkewBrace N G, S.val.OneComm)
  (h : HasDuals G N) (h' : HasDuals N G)
include hG hN hoddG hoddN h1 h2 h h'

/-- The first symmetry, `ẽ(G, N) = ẽ(N, G)`. -/
theorem eTilde_eq_of_hasDuals : eTilde G N = eTilde N G := by
  obtain ⟨Φ, -, -⟩ := exists_equiv_of_hasDuals hG hN hoddG hoddN h1 h2 h h'
  rw [eTilde_eq_card_braceIsoClasses, eTilde_eq_card_braceIsoClasses, Nat.card_congr Φ]

/-- The second symmetry, `|Aut N| e(G, N) = |Aut G| e(N, G)`. -/
theorem hgsCount_eq_of_hasDuals :
    (Nat.card (MulAut N) : ℚ) * hgsCount G N = Nat.card (MulAut G) * hgsCount N G := by
  classical
  obtain ⟨Φ, -, hΦ⟩ := exists_equiv_of_hasDuals hG hN hoddG hoddN h1 h2 h h'
  have := Fintype.ofFinite (BraceIsoClasses G N)
  have := Fintype.ofFinite (BraceIsoClasses N G)
  rw [card_mulAut_mul_hgsCount, card_mulAut_mul_hgsCount, ← Φ.sum_comp autWeight,
    mul_comm (Nat.card (MulAut G) : ℚ)]
  exact congrArg _ (Finset.sum_congr rfl fun q _ => (hΦ q).symm)

end Symmetry
end SkewBraces
