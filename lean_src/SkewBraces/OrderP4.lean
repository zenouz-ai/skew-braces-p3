import SkewBraces.DualityP4

/-!
# The symmetry fails at order `p⁴` (Proposition 8.9 of the paper)

For `p > 3` let `A = C_p⁴` and `P = M₁ × C_p`. There are fewer skew braces with groups
`(B, ⊙) ≅ A` and `(B, ⊕) ≅ P` than with the two groups exchanged. The two theorems at the end were
approved by the author as statements before the proofs were written.
-/

open scoped commutatorElement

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

/-- The isomorphism from `S` to its transport along `e`. -/
def SkewBrace.transportIso (S : SkewBrace B) (e : B ≃* C) : BraceIso S (S.transport e) :=
  ⟨⟨e, e.map_mul, fun a b => by simp [SkewBrace.transport]⟩, e.symm, e.left_inv, e.right_inv⟩

/-- A skew brace is determined by its two operations. -/
theorem SkewBrace.ext_circ {S T : SkewBrace B} (h : ∀ a b, S.circ a b = T.circ a b) : S = T := by
  refine SkewBrace.ext (funext₂ h) (S.circOne_eq_one.trans T.circOne_eq_one.symm) (funext fun a => ?_)
  apply S.circ_left_injective a
  rw [S.circ_inv_right, h, T.circ_inv_right, S.circOne_eq_one, T.circOne_eq_one]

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

namespace OrderP4

open OrderP3 SkewBrace Multiplicative

variable {p : ℕ} [Fact p.Prime]

/-! ### The map from skew braces with groups `(A, P)` to skew braces with groups `(P, A)` -/

theorem m1xCp_pow_prime (hp : 2 < p) (a : M1xCp p) : a ^ p = 1 :=
  Prod.ext (m1_pow_prime p hp a.1) (cyc_pow_prime p a.2)

/-- The commutator subgroup of `M₁ × C_p` is `Z(M₁) × 1`. -/
theorem commutator_M1xCp :
    Nat.card (commutator (M1xCp p)) = p ∧ commutator (M1xCp p) ≤ Subgroup.center (M1xCp p) := by
  let Z : Subgroup (M1xCp p) := (Subgroup.center (M1 p)).prod ⊥
  have hZ : Nat.card Z = p := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot, mul_one,
      card_center_eq_prime p (card_M1 p) (m1_not_comm p)]
  have hle : commutator (M1xCp p) ≤ Z := Subgroup.commutator_le.mpr fun a _ b _ =>
    Subgroup.mem_prod.mpr ⟨commutator_mem_center p (card_M1 p) a.1 b.1,
      Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a.2 b.2))⟩
  have hdvd := Subgroup.card_dvd_of_le hle
  rw [hZ] at hdvd
  refine ⟨((Nat.dvd_prime Fact.out).mp hdvd).resolve_left fun h => ?_,
    fun x hx => Subgroup.mem_center_iff.mpr fun y => Prod.ext
      (Subgroup.mem_center_iff.mp (Subgroup.mem_prod.mp (hle hx)).1 y.1) (mul_comm _ _)⟩
  refine m1_not_comm p fun a b => commutatorElement_eq_one_iff_mul_comm.mp ?_
  have h1 : ⁅((a, 1) : M1xCp p), (b, 1)⁆ ∈ commutator (M1xCp p) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [Subgroup.card_eq_one.mp h, Subgroup.mem_bot] at h1
  exact congrArg Prod.fst h1

theorem isAbelianOverM1xCp (hp : 3 < p) (S : GSkewBrace (CpFourth p) (M1xCp p)) :
    IsAbelianOverM1xCp p S.val where
  circ_comm a b := by
    obtain ⟨e⟩ := S.2
    exact congrArg CircElem.val (e.injective (a₁ := ⟨a⟩ * ⟨b⟩) (a₂ := ⟨b⟩ * ⟨a⟩)
      (by rw [map_mul, map_mul, mul_comm]))
  card := card_M1xCp p
  exp := m1xCp_pow_prime (by omega)
  card_commutator := commutator_M1xCp.1
  commutator_le := commutator_M1xCp.2

/-- The dual of a skew brace with groups `(A, P)`, with its additive group identified with `A`. -/
def dualP4 (hp : 3 < p) (S : GSkewBrace (CpFourth p) (M1xCp p)) :
    GSkewBrace (M1xCp p) (CpFourth p) :=
  let h := isAbelianOverM1xCp hp S
  let e := (h.nonempty_twist_mulEquiv hp).some
  ⟨(twist h.form).transport e, (h.nonempty_twist_circ_mulEquiv hp).map fun i =>
    ((twist h.form).transportIso e).circEquiv.symm.trans i⟩

def dualP4Iso (hp : 3 < p) (S : GSkewBrace (CpFourth p) (M1xCp p)) :
    BraceIso (twist (isAbelianOverM1xCp hp S).form) (dualP4 hp S).val :=
  (twist (isAbelianOverM1xCp hp S).form).transportIso _

/-- Isomorphisms `S → T` are the same as isomorphisms between the duals. -/
def braceIsoDualEquiv (hp : 3 < p) (S T : GSkewBrace (CpFourth p) (M1xCp p)) :
    BraceIso S.val T.val ≃ BraceIso (dualP4 hp S).val (dualP4 hp T).val :=
  let hS := isAbelianOverM1xCp hp S
  let hT := isAbelianOverM1xCp hp T
  let eS : M1xCp p ≃ Twist hS.form := ⟨Twist.mk, Twist.val, fun _ => rfl, fun _ => rfl⟩
  let eT : M1xCp p ≃ Twist hT.form := ⟨Twist.mk, Twist.val, fun _ => rfl, fun _ => rfl⟩
  ((braceIsoEquiv _ _).trans (((eS.equivCongr eT).subtypeEquiv fun f =>
    IsAbelianOverM1xCp.isBraceMap_iff hp hS hT f).trans (braceIsoEquiv _ _).symm)).trans
    (BraceIso.congr (dualP4Iso hp S) (dualP4Iso hp T))

/-- The map `B ↦ B'` on isomorphism classes. -/
def dualClass (hp : 3 < p) :
    BraceIsoClasses (CpFourth p) (M1xCp p) → BraceIsoClasses (M1xCp p) (CpFourth p) :=
  Quotient.map (dualP4 hp) fun S T ⟨e⟩ => ⟨braceIsoDualEquiv hp S T e⟩

theorem dualClass_injective (hp : 3 < p) : Function.Injective (dualClass (p := p) hp) := by
  intro q r
  induction q using Quotient.inductionOn with | h S => ?_
  induction r using Quotient.inductionOn with | h T => ?_
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  exact Quotient.sound ⟨(braceIsoDualEquiv hp S T).symm e⟩

theorem autWeight_dualClass (hp : 3 < p) (q : BraceIsoClasses (CpFourth p) (M1xCp p)) :
    autWeight (dualClass hp q) = autWeight q := by
  induction q using Quotient.inductionOn with | h S => ?_
  exact congrArg (fun n : ℕ => (n : ℚ)⁻¹) (Nat.card_congr (braceIsoDualEquiv hp S S)).symm

/-- All maps `λ_a` of a dual commute, because they are the maps of a skew brace with abelian second group. -/
theorem dualP4_lambda_comm (hp : 3 < p) (S : GSkewBrace (CpFourth p) (M1xCp p)) (a b c : CpFourth p) :
    (dualP4 hp S).val.lambdaFun a ((dualP4 hp S).val.lambdaFun b c) =
      (dualP4 hp S).val.lambdaFun b ((dualP4 hp S).val.lambdaFun a c) := by
  let e := dualP4Iso hp S
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  rw [← e.map_lambda, ← e.map_lambda, ← e.map_lambda, ← e.map_lambda]
  congr 1
  apply Twist.ext
  rw [lambdaFun_twist, lambdaFun_twist, lambdaFun_twist, lambdaFun_twist, S.val.lambdaFun_comp,
    S.val.lambdaFun_comp, (isAbelianOverM1xCp hp S).circ_comm]

/-! ### A skew brace that the map misses -/

/-- The element of `C_p⁴` with coordinates `a, b, c, d`. -/
def vec4 (a b c d : ZMod p) : CpFourth p := (ofAdd a, ofAdd b, ofAdd c, ofAdd d)

omit [Fact p.Prime] in
theorem ext4 {u v : CpFourth p} (h1 : toAdd u.1 = toAdd v.1) (h2 : toAdd u.2.1 = toAdd v.2.1)
    (h3 : toAdd u.2.2.1 = toAdd v.2.2.1) (h4 : toAdd u.2.2.2 = toAdd v.2.2.2) : u = v :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- The skew brace of the paper, given there by the regular subgroup `⟨X, Y, W, D⟩`. Its maps are
`λ_u(v) = (v₁, v₂, v₃ + u₂v₁ + 2u₁v₂, v₄ + (u₃ - u₁u₂)v₁ + u₁²v₂ + u₁v₃)`. -/
def missedBrace : SkewBrace (CpFourth p) where
  circ u v := vec4 (toAdd u.1 + toAdd v.1) (toAdd u.2.1 + toAdd v.2.1)
    (toAdd u.2.2.1 + toAdd v.2.2.1 + toAdd u.2.1 * toAdd v.1 + 2 * toAdd u.1 * toAdd v.2.1)
    (toAdd u.2.2.2 + toAdd v.2.2.2 + (toAdd u.2.2.1 - toAdd u.1 * toAdd u.2.1) * toAdd v.1 +
      toAdd u.1 ^ 2 * toAdd v.2.1 + toAdd u.1 * toAdd v.2.2.1)
  circOne := 1
  circInv u := vec4 (-toAdd u.1) (-toAdd u.2.1) (-toAdd u.2.2.1 + 3 * toAdd u.1 * toAdd u.2.1)
    (-toAdd u.2.2.2 + 2 * toAdd u.1 * toAdd u.2.2.1 - 3 * toAdd u.1 ^ 2 * toAdd u.2.1)
  circ_assoc u v w := by apply ext4 <;> simp only [vec4, toAdd_ofAdd] <;> ring
  one_circ u := by apply ext4 <;> simp [vec4]
  circ_one u := by apply ext4 <;> simp [vec4]
  inv_circ u := by
    apply ext4 <;> simp only [vec4, toAdd_ofAdd, Prod.fst_one, Prod.snd_one, toAdd_one] <;> ring
  brace u v w := by
    apply ext4 <;> simp only [vec4, toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
      Prod.snd_inv, toAdd_mul, toAdd_inv] <;> ring

/-- Its second group is `M₁ × C_p`: the commutators are the elements `(0, 0, c, 0)`. -/
theorem nonempty_missedBrace_mulEquiv (hp : 3 < p) :
    Nonempty (CircElem (missedBrace (p := p)) ≃* M1xCp p) := by
  let z : Cyc p →* CircElem (missedBrace (p := p)) := MonoidHom.mk' (fun c => ⟨vec4 0 0 (toAdd c) 0⟩)
    fun c d => CircElem.ext <| by
      change vec4 0 0 (toAdd (c * d)) 0 = missedBrace.circ (vec4 0 0 (toAdd c) 0) (vec4 0 0 (toAdd d) 0)
      apply ext4 <;> simp [missedBrace, vec4]
  have hz : Function.Injective z := fun c d h => congrArg (fun x => x.val.2.2.1) h
  have hcomm : ∀ a b : CircElem (missedBrace (p := p)), ⁅a, b⁆ =
      z (ofAdd (toAdd a.val.1 * toAdd b.val.2.1 - toAdd b.val.1 * toAdd a.val.2.1)) := fun a b => by
    have h : a * b = z (ofAdd (toAdd a.val.1 * toAdd b.val.2.1 - toAdd b.val.1 * toAdd a.val.2.1)) *
        (b * a) := CircElem.ext <| by
      change missedBrace.circ a.val b.val = missedBrace.circ (vec4 0 0 _ 0) (missedBrace.circ b.val a.val)
      apply ext4 <;> simp only [missedBrace, vec4, toAdd_ofAdd] <;> ring
    rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, h, mul_inv_cancel_right]
  refine nonempty_mulEquiv_M1xCp ((card_circElem _).trans (card_CpFourth p))
    (circ_pow_eq_one hp (card_CpFourth p) (fun a => ?_) _) (fun h => ?_) z.range ?_ ?_
    fun a b => ⟨_, (hcomm a b).symm⟩
  · exact Prod.ext (cyc_pow_prime p _) (Prod.ext (cyc_pow_prime p _)
      (Prod.ext (cyc_pow_prime p _) (cyc_pow_prime p _)))
  · have h1 := hcomm ⟨vec4 1 0 0 0⟩ ⟨vec4 0 1 0 0⟩
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (h _ _), ← map_one z] at h1
    have h2 := congrArg toAdd (hz h1)
    simp [vec4] at h2
  · rw [← Nat.card_congr (MonoidHom.ofInjective hz).toEquiv, card_Cyc]
  · rintro _ ⟨c, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun x => CircElem.ext ?_
    change missedBrace.circ x.val (vec4 0 0 (toAdd c) 0) = missedBrace.circ (vec4 0 0 (toAdd c) 0) x.val
    apply ext4 <;> simp only [missedBrace, vec4, toAdd_ofAdd] <;> ring

/-- The map on isomorphism classes is not onto: in `missedBrace` the maps `λ_a` do not all commute. -/
theorem exists_not_mem_range_dualClass (hp : 3 < p) : ∃ r, r ∉ Set.range (dualClass (p := p) hp) := by
  refine ⟨Quotient.mk _ ⟨missedBrace, nonempty_missedBrace_mulEquiv hp⟩, ?_⟩
  rintro ⟨q, hq⟩
  induction q using Quotient.inductionOn with | h S => ?_
  obtain ⟨e⟩ := Quotient.exact hq
  obtain ⟨a, ha⟩ := e.surjective (vec4 1 0 0 0)
  obtain ⟨b, hb⟩ := e.surjective (vec4 0 1 0 0)
  have h := congrArg e.toFun (dualP4_lambda_comm hp S a b a)
  rw [e.map_lambda, e.map_lambda, e.map_lambda, e.map_lambda, ha, hb] at h
  have h4 := congrArg (fun x : CpFourth p => toAdd x.2.2.2) h
  simp [missedBrace, vec4] at h4

/-! ### Proposition 8.9 -/

variable (p)

/-- **Proposition 8.9, first part.** `ẽ(C_p⁴, M₁ × C_p) < ẽ(M₁ × C_p, C_p⁴)` for `p > 3`. -/
theorem eTilde_CpFourth_M1xCp_lt (hp : 3 < p) :
    eTilde (CpFourth p) (M1xCp p) < eTilde (M1xCp p) (CpFourth p) := by
  rw [eTilde_eq_card_braceIsoClasses, eTilde_eq_card_braceIsoClasses]
  refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ (dualClass_injective hp)) fun h => ?_
  obtain ⟨r, hr⟩ := exists_not_mem_range_dualClass (p := p) hp
  exact hr (((Nat.bijective_iff_injective_and_card _).mpr ⟨dualClass_injective hp, h⟩).2 r)

/-- **Proposition 8.9, second part.** With `A = C_p⁴` and `P = M₁ × C_p`,
`|Aut P| · e(A, P) < |Aut A| · e(P, A)` for `p > 3`. -/
theorem card_mulAut_mul_hgsCount_lt (hp : 3 < p) :
    (Nat.card (MulAut (M1xCp p)) : ℚ) * hgsCount (CpFourth p) (M1xCp p) <
      Nat.card (MulAut (CpFourth p)) * hgsCount (M1xCp p) (CpFourth p) := by
  classical
  have := Fintype.ofFinite (BraceIsoClasses (CpFourth p) (M1xCp p))
  have := Fintype.ofFinite (BraceIsoClasses (M1xCp p) (CpFourth p))
  rw [card_mulAut_mul_hgsCount, card_mulAut_mul_hgsCount,
    mul_comm (Nat.card (MulAut (M1xCp p)) : ℚ)]
  refine mul_lt_mul_of_pos_left ?_
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))
  obtain ⟨r, hr⟩ := exists_not_mem_range_dualClass (p := p) hp
  calc ∑ q, autWeight q = ∑ q, autWeight (dualClass hp q) :=
        Finset.sum_congr rfl fun q _ => (autWeight_dualClass hp q).symm
    _ = ∑ r ∈ Finset.univ.image (dualClass hp), autWeight r :=
        (Finset.sum_image fun _ _ _ _ h => dualClass_injective hp h).symm
    _ < ∑ r, autWeight r := Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ r)
        (by simpa using hr) (autWeight_pos r) fun _ _ _ => (autWeight_pos _).le

end OrderP4
end SkewBraces
