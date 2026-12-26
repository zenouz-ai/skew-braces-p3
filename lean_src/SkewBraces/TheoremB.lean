import SkewBraces.Duality
import SkewBraces.TheoremA

set_option linter.style.header false

/-!
# Theorem B: symmetry of the skew brace tables at order `p³`

For `p > 3`, every skew brace of order `p³` whose two groups are not isomorphic has a unique dual
form twisting its addition so that the two groups exchange places. This duality is an involution,
preserves brace isomorphisms, and gives a bijection on isomorphism classes.
-/

open scoped commutatorElement
open SkewBraces.OrderP3 Multiplicative

noncomputable section
namespace SkewBraces
namespace SkewBrace

variable {B : Type*} [Group B] {S : SkewBrace B}

/-- The form `ω` of Proposition 8.3: each non-commutative operation of `S` becomes commutative. -/
def TwistForm.IsDual (ω : TwistForm S) : Prop :=
  ((¬ ∀ a b : B, a * b = b * a) → ∀ u v : Twist ω, u * v = v * u) ∧
    ((¬ ∀ a b : CircElem S, a * b = b * a) → ∀ u v : CircElem (twist ω), u * v = v * u)

/-- Lemma 8.1, last part: the part of the annihilator on which `ω` vanishes stays in it. -/
theorem mem_annihilator_twist (ω : TwistForm S) {z : B} (hz : z ∈ S.annihilator)
    (h : ∀ b, ω.toFun z b = 1) :
    (⟨z⟩ : Twist ω) ∈ (twist ω).annihilator :=
  ⟨Subgroup.mem_center_iff.mpr fun x => Twist.ext <| by
      rw [Twist.val_mul, Twist.val_mul, h x.val, ω.antisymm x.val z, h x.val, inv_one,
        mul_one, mul_one, ann_mul_comm hz],
    MulEquiv.ext fun x => Twist.ext <| by
      rw [lambdaAut_apply, lambdaFun_twist, ← S.lambdaAut_apply, hz.2.1]; rfl,
    fun a => Twist.ext <| by
      rw [lambdaAut_apply, lambdaFun_twist, ← S.lambdaAut_apply, hz.2.2]⟩

/-! ### Types, invariants, and annihilator structure at order `p³` -/

private theorem finite_circ [Finite B] : Finite (CircElem S) :=
  Finite.of_injective CircElem.val fun _ _ => CircElem.ext
private theorem finite_twist [Finite B] (ω : TwistForm S) : Finite (Twist ω) :=
  Finite.of_injective Twist.val fun _ _ => Twist.ext
private theorem card_circ : Nat.card (CircElem S) = Nat.card B :=
  Nat.card_congr ⟨CircElem.val, CircElem.mk, fun _ => rfl, fun _ => rfl⟩
private theorem card_twist (ω : TwistForm S) : Nat.card (Twist ω) = Nat.card B :=
  Nat.card_congr ⟨Twist.val, Twist.mk, fun _ => rfl, fun _ => rfl⟩

private theorem isComm_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (∀ a b : G, a * b = b * a) ↔ (∀ a b : H, a * b = b * a) :=
  ⟨fun h a b => by simpa using congrArg e (h (e.symm a) (e.symm b)),
   fun h a b => e.injective (by simpa [map_mul] using h (e a) (e b))⟩
private theorem pow_p_iff {G H : Type*} [Group G] [Group H] {p : ℕ} (e : G ≃* H) :
    (∀ x : G, x ^ p = 1) ↔ (∀ x : H, x ^ p = 1) :=
  ⟨fun h x => by simpa [map_pow] using congrArg e (h (e.symm x)),
   fun h x => e.injective (by simpa [map_pow] using h (e x))⟩

private theorem isType_inv {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type*} [Group G] :
    (P3Type.cpCubed.IsType p G → (∀ a b : G, a * b = b * a) ∧ (∀ x : G, x ^ p = 1)) ∧
    (P3Type.m1.IsType p G → (¬ ∀ a b : G, a * b = b * a) ∧ (∀ x : G, x ^ p = 1)) ∧
    (P3Type.cp2xCp.IsType p G → (∀ a b : G, a * b = b * a) ∧ (¬ ∀ x : G, x ^ p = 1)) ∧
    (P3Type.m2.IsType p G → (¬ ∀ a b : G, a * b = b * a) ∧ (¬ ∀ x : G, x ^ p = 1)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : (p : ZMod (p ^ 2)) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (Fact.out : p.Prime).pos ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have : 1 < p := (Fact.out : p.Prime).one_lt; nlinarith
  refine ⟨fun ⟨e⟩ => ⟨(isComm_iff e).mpr fun _ _ => by ext <;> simp [mul_comm],
      (pow_p_iff e).mpr fun _ => by ext <;> simp [toAdd_pow, nsmul_eq_mul]⟩,
    fun ⟨e⟩ => ⟨(isComm_iff e).not.mpr (m1_not_comm p), (pow_p_iff e).mpr (m1_pow_prime p hp)⟩,
    fun ⟨e⟩ => ⟨(isComm_iff e).mpr fun _ _ => by ext <;> simp [mul_comm],
      (pow_p_iff e).not.mpr fun h => hp0 <| by
        simpa [cp2xCp_pow_p] using congrArg (fun g : Cp2xCp p => toAdd g.1) (h (ofAdd 1, 1))⟩,
    fun ⟨e⟩ => ⟨(isComm_iff e).not.mpr (m2_not_comm p),
      (pow_p_iff e).not.mpr fun h => hp0 <| by
        have h1 := congrArg (fun g : M2 p => toAdd g.left) (h (SemidirectProduct.inl (ofAdd 1)))
        rw [← map_pow SemidirectProduct.inl, SemidirectProduct.left_inl] at h1
        simpa [toAdd_pow, nsmul_eq_mul] using h1⟩⟩

private theorem types_of_nonIso {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p)
    (hB : Nat.card B = p ^ 3) (hne : IsEmpty (CircElem S ≃* B)) :
    (P3Type.cpCubed.IsType p (CircElem S) ∧ P3Type.m1.IsType p B) ∨
      (P3Type.m1.IsType p (CircElem S) ∧ P3Type.cpCubed.IsType p B) ∨
      (P3Type.cp2xCp.IsType p (CircElem S) ∧ P3Type.m2.IsType p B) ∨
      (P3Type.m2.IsType p (CircElem S) ∧ P3Type.cp2xCp.IsType p B) := by
  have : Finite (CircElem S) := finite_circ
  obtain ⟨s, t, hs, ht, heT, -⟩ := main_table hp (CircElem S) B (card_circ.trans hB) hB
  have hst : s ≠ t := by
    rintro rfl; have hs' := (hs s).mpr rfl; have ht' := (ht s).mpr rfl
    cases s <;> obtain ⟨e1⟩ := hs' <;> obtain ⟨e2⟩ := ht' <;> exact hne.false (e1.trans e2.symm)
  have hne0 : eTilde (CircElem S) B ≠ 0 := by
    rw [eTilde_eq_card_braceIsoClasses]
    have : Finite (RegSub (CircElem S) B) := Finite.of_injective Subtype.val Subtype.val_injective
    have : Finite (Quot fun H K : RegSub (CircElem S) B => AutConj B H.val K.val) :=
      Finite.of_surjective _ Quot.exists_rep
    have : Finite (BraceIsoClasses (CircElem S) B) :=
      Finite.of_equiv _ (autConjQuotEquivBraceIsoClasses (CircElem S) B)
    have : Nonempty (BraceIsoClasses (CircElem S) B) := ⟨Quotient.mk _ ⟨S, ⟨MulEquiv.refl _⟩⟩⟩
    exact Nat.card_pos.ne'
  rw [heT] at hne0; have hs' := (hs s).mpr rfl; have ht' := (ht t).mpr rfl
  cases s <;> cases t <;> simp [skewBraceTable] at hne0 <;> try exact (hst rfl).elim
  exacts [Or.inr <| Or.inr <| Or.inl ⟨hs', ht'⟩, Or.inl ⟨hs', ht'⟩,
    Or.inr <| Or.inl ⟨hs', ht'⟩, Or.inr <| Or.inr <| Or.inr ⟨hs', ht'⟩]

private theorem one_comm {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p)
    (hB : Nat.card B = p ^ 3) (hne : IsEmpty (CircElem S ≃* B)) :
    ((¬ ∀ a b : B, a * b = b * a) ∧ (∀ a b : CircElem S, a * b = b * a)) ∨
      ((∀ a b : B, a * b = b * a) ∧ (¬ ∀ a b : CircElem S, a * b = b * a)) := by
  have hp2 : 2 < p := by omega
  rcases types_of_nonIso hp hB hne with ⟨hC, hB⟩ | ⟨hC, hB⟩ | ⟨hC, hB⟩ | ⟨hC, hB⟩
  · exact Or.inl ⟨((isType_inv hp2).2.1 hB).1, ((isType_inv hp2).1 hC).1⟩
  · exact Or.inr ⟨((isType_inv hp2).1 hB).1, ((isType_inv hp2).2.1 hC).1⟩
  · exact Or.inl ⟨((isType_inv hp2).2.2.2 hB).1, ((isType_inv hp2).2.2.1 hC).1⟩
  · exact Or.inr ⟨((isType_inv hp2).2.2.1 hB).1, ((isType_inv hp2).2.2.2 hC).1⟩

private theorem zpow_eq_pow_zmod {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {g : G} (hg : g ^ p = 1) (m : ℤ) : g ^ m = g ^ (m : ZMod p).val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ m - ((m : ZMod p).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  nth_rw 1 [show m = ((m : ZMod p).val : ℤ) + (p : ℤ) * k by linarith]
  rw [zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hg, one_zpow, mul_one]

private theorem card_quot_sq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : Nat.card G = p ^ 3) (hN : Nat.card N = p) :
    Nat.card (G ⧸ N) = p ^ 2 := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rw [hG, hN] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (by convert hmul.symm using 1; ring)

private theorem pGroup_fix_prime {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (hH : IsPGroup p H) (K : Subgroup B) [Finite K] (hK : Nat.card K = p)
    (act : H →* MulAut B) (hinv : ∀ h (x : K), act h x ∈ K) : ∀ h (x : K), act h x = x := by
  let : MulAction H K :=
    { smul := fun h x => ⟨act h x, hinv h x⟩
      one_smul := fun x => Subtype.ext (show act 1 x = x by simp)
      mul_smul := fun g h x => Subtype.ext (show act (g * h) x = act g (act h x) by simp) }
  have hdvd : p ∣ Nat.card (MulAction.fixedPoints H K) := Nat.modEq_zero_iff_dvd.mp <|
    (hH.card_modEq_card_fixedPoints K).symm.trans (hK ▸ Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have : Nonempty (MulAction.fixedPoints H K) := ⟨⟨1, fun h => Subtype.ext (map_one (act h))⟩⟩
  have heq := le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
    (hK.symm ▸ Nat.le_of_dvd Nat.card_pos hdvd)
  have hsurj := ((Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, heq⟩).2
  intro h x; obtain ⟨y, rfl⟩ := hsurj x; exact congrArg Subtype.val (y.property h)

private def lambdaHomCirc (S : SkewBrace B) : CircElem S →* MulAut B :=
  ⟨⟨fun a => S.lambdaAut a.val, S.lambdaAut_circOne⟩, fun a b => S.lambdaAut_circ a.val b.val⟩
private theorem circ_annL {z : B} (hz : z ∈ S.annihilator) (a : B) : S.circ z a = z * a := by
  rw [circ_eq, hz.2.1, MulAut.one_apply]
private def annCirc (S : SkewBrace B) : Subgroup (CircElem S) where
  carrier := {x | x.val ∈ S.annihilator}
  one_mem' := by change S.circOne ∈ S.annihilator; rw [S.circOne_eq_one]; exact one_mem _
  mul_mem' {x y} hx hy := by
    change S.circ x.val y.val ∈ S.annihilator; rw [circ_annL hx]; exact mul_mem hx hy
  inv_mem' {x} hx := by
    change S.circInv x.val ∈ S.annihilator
    rw [show S.circInv x.val = x.val⁻¹ from S.circ_left_injective x.val <| by
      rw [S.circ_inv_right, S.circOne_eq_one, circ_annL hx, mul_inv_cancel]]
    exact inv_mem hx
private theorem annCirc_le_center (S : SkewBrace B) : annCirc S ≤ Subgroup.center (CircElem S) :=
  fun _ hz => Subgroup.mem_center_iff.mpr fun a => CircElem.ext <| by
    change S.circ a.val _ = S.circ _ a.val; rw [circ_eq, hz.2.2, circ_annL hz, ann_mul_comm hz]
private theorem ann_normal (S : SkewBrace B) : S.annihilator.Normal :=
  ⟨fun _ hn g => by rw [ann_mul_comm hn g, mul_inv_cancel_right]; exact hn⟩

private theorem comm_mem_of_card_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : Nat.card G = p ^ 3) (hN : Nat.card N = p) (a b : G) :
    ⁅a, b⁆ ∈ N := by
  have hc := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (card_quot_sq N hG hN)
  refine (QuotientGroup.eq_one_iff _).mp ?_; change QuotientGroup.mk' N ⁅a, b⁆ = 1
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
    isMulCommutative_iff.mp hc (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)]; simp [mul_assoc]

private theorem mem_ann_transport {N : Type*} [Group N] (e : B ≃* N) (z : B) :
    e z ∈ (S.transport e).annihilator ↔ z ∈ S.annihilator := by
  have hl : ∀ a b, (S.transport e).lambdaFun (e a) (e b) = e (S.lambdaFun a b) := fun a b => by
    simp [lambdaFun_apply, SkewBrace.transport, map_mul, map_inv]
  refine ⟨fun ⟨hc, h1, hf⟩ => ⟨Subgroup.mem_center_iff.mpr fun x => e.injective <| by
      simpa [map_mul] using Subgroup.mem_center_iff.mp hc (e x),
    MulEquiv.ext fun x => e.injective <| by
      have h := congrArg (fun f : MulAut N => f (e x)) h1; rw [lambdaAut_apply, hl] at h
      simpa using h,
    fun a => e.injective <| by have h := hf (e a); rw [lambdaAut_apply, hl] at h; simpa using h⟩,
    fun ⟨hc, h1, hf⟩ => ⟨Subgroup.mem_center_iff.mpr fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      simpa [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hc y),
    MulEquiv.ext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x; rw [lambdaAut_apply, hl]
      simpa using congrArg (fun f : MulAut B => e (f y)) h1,
    fun a => by
      obtain ⟨y, rfl⟩ := e.surjective a
      rw [lambdaAut_apply, hl, ← S.lambdaAut_apply, hf y]⟩⟩

private theorem card_ann_ge {p : ℕ} {N : Type*} [Group N] [Finite B] (e : B ≃* N)
    {K : Subgroup N} (hK : Nat.card K = p) (hKle : K ≤ (S.transport e).annihilator) :
    p ≤ Nat.card S.annihilator := by
  have : Finite N := Finite.of_equiv B e.toEquiv
  have hc : Nat.card (S.transport e).annihilator = Nat.card S.annihilator :=
    Nat.card_congr ⟨fun x => ⟨e.symm x.val, (mem_ann_transport e _).mp (by simp [x.property])⟩,
      fun x => ⟨e x.val, (mem_ann_transport e _).mpr x.property⟩,
      fun _ => Subtype.ext (e.apply_symm_apply _), fun _ => Subtype.ext (e.symm_apply_apply _)⟩
  rw [← hK, ← hc]; exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hKle)

private theorem ann_structure {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p)
    (hB : Nat.card B = p ^ 3) (hne : IsEmpty (CircElem S ≃* B)) :
    Nat.card S.annihilator = p ∧ (∀ x : B, x ^ p ∈ S.annihilator) ∧
      (∀ a b : B, ⁅a, b⁆ ∈ S.annihilator) ∧ (∀ a b : B, S.circComm a b ∈ S.annihilator) := by
  have : Finite (CircElem S) := finite_circ
  have hC : Nat.card (CircElem S) = p ^ 3 := card_circ.trans hB; have hp2 : 2 < p := by omega
  have hcardAC : Nat.card (annCirc S) = Nat.card S.annihilator :=
    Nat.card_congr ⟨fun x => ⟨x.val.val, x.property⟩, fun x => ⟨⟨x.val⟩, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcore : Nat.card S.annihilator = p ∧ ∀ x : B, x ^ p ∈ S.annihilator := by
    rcases one_comm hp hB hne with ⟨hncB, hcommC⟩ | ⟨hcommB, hncC⟩
    · have hZ := card_center_eq_prime p hB hncB
      have hfix := pGroup_fix_prime (IsPGroup.of_card hC) (Subgroup.center B) hZ (lambdaHomCirc S)
        (fun h x => Subgroup.mem_center_iff.mpr fun y => by
          obtain ⟨u, rfl⟩ := (S.lambdaAut h.val).surjective y
          change (S.lambdaAut h.val) u * (S.lambdaAut h.val) x =
            (S.lambdaAut h.val) x * (S.lambdaAut h.val) u
          rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp x.property u])
      have hAnn : S.annihilator = Subgroup.center B := le_antisymm (fun _ hz => hz.1) fun z hz =>
        ⟨hz, MulEquiv.ext fun a => mul_left_cancel (a := z) <| by
          have hc : S.circ z a = S.circ a z := congrArg CircElem.val (hcommC ⟨z⟩ ⟨a⟩)
          have hza : S.lambdaAut a z = z := hfix ⟨a⟩ ⟨z, hz⟩
          rwa [circ_eq, circ_eq, hza, Subgroup.mem_center_iff.mp hz a] at hc,
        fun a => hfix ⟨a⟩ ⟨z, hz⟩⟩
      refine ⟨hAnn ▸ hZ, fun x => hAnn ▸ (QuotientGroup.eq_one_iff _).mp ?_⟩
      change (QuotientGroup.mk' (Subgroup.center B) x) ^ p = 1
      have hq := card_quot_sq (Subgroup.center B) hB hZ; by_contra hne1
      have hord : orderOf (QuotientGroup.mk' (Subgroup.center B) x) = p ^ 2 :=
        orderOf_eq_prime_pow (n := 1) (by simpa using hne1) (by rw [← hq]; exact pow_card_eq_one')
      have : IsCyclic (B ⧸ Subgroup.center B) := isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨_, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hq])⟩
      exact hncB (isMulCommutative_iff.mp (isMulCommutative_of_isCyclic_quotient_center_self B))
    · have hle : Nat.card S.annihilator ≤ p := by
        rw [← hcardAC, ← card_center_eq_prime p hC hncC]
        exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (annCirc_le_center S))
      rcases types_of_nonIso hp hB hne with ⟨_, h⟩ | ⟨_, ⟨eB⟩⟩ | ⟨_, h⟩ | ⟨_, ⟨eB⟩⟩
      · exact (((isType_inv hp2).2.1 h).1 hcommB).elim
      · set T := S.transport eB
        obtain ⟨L, hL, hfix⟩ := exists_fixesLine p hp2 T.isRegular_toSubgroup
        have hLle : L ≤ T.annihilator := fun l hl => by
          obtain ⟨a, ha⟩ := (SkewBrace.mem_toSubgroup T).mp (hfix l hl).1
          have hal : a = l := by simpa using congrArg SemidirectProduct.left ha
          exact ⟨Subgroup.mem_center_iff.mpr fun _ => by ext <;> simp [mul_comm],
            by simpa [hal] using congrArg SemidirectProduct.right ha,
            fun x => (hfix l hl).2 (T.holEmbedding x) ⟨x, rfl⟩⟩
        exact ⟨le_antisymm hle (card_ann_ge eB hL hLle), fun x => by
          rw [((isType_inv hp2).1 ⟨eB⟩).2 x]; exact one_mem _⟩
      · exact (((isType_inv hp2).2.2.2 h).1 hcommB).elim
      · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
        set T := S.transport eB
        let powP : Cp2xCp p →* Cp2xCp p := ⟨⟨(· ^ p), one_pow p⟩, fun x y =>
          Commute.mul_pow (show x * y = y * x by ext <;> simp [mul_comm]) p⟩
        have hKcard : Nat.card powP.range = p := by
          let g : ZMod p → powP.range := fun z => ⟨(ofAdd (mulP p z), 1),
            ⟨(ofAdd (z.val : ZMod (p ^ 2)), 1), by
              change ((ofAdd (z.val : ZMod (p ^ 2)), 1) : Cp2xCp p) ^ p = _
              rw [cp2xCp_pow_p]; simp [← mulP_redP, redP]⟩⟩
          have hg : Function.Bijective g :=
            ⟨fun _ _ h => mulP_injective p (by simpa [g] using congrArg (fun x => toAdd x.val.1) h),
             fun ⟨x, y, hy⟩ => ⟨redP p (toAdd y.1), Subtype.ext <| by
               change (ofAdd (mulP p _), 1) = x; rw [← hy]; change _ = y ^ p
               rw [cp2xCp_pow_p, mulP_redP]⟩⟩
          rw [Nat.card_congr (Equiv.ofBijective g hg).symm]; simp
        have : Finite (CircElem T) := finite_circ
        have hCT : Nat.card (CircElem T) = p ^ 3 := card_circ.trans (card_Cp2xCp p)
        have hfix := pGroup_fix_prime (IsPGroup.of_card hCT) powP.range hKcard (lambdaHomCirc T)
          (fun h ⟨x, y, hy⟩ => ⟨T.lambdaAut h.val y, by
            change (T.lambdaAut h.val y) ^ p = (T.lambdaAut h.val) x
            rw [← map_pow]; exact congrArg _ hy⟩)
        have hKle : powP.range ≤ T.annihilator := by
          rintro _ ⟨y, rfl⟩
          have hy : y ^ p = (ofAdd (mulP p (redP p (toAdd y.1))), 1) := by
            rw [cp2xCp_pow_p, mulP_redP]
          obtain ⟨a, ha⟩ := (SkewBrace.mem_toSubgroup T).mp
            (inl_mulP_mem p hp T.isRegular_toSubgroup (redP p (toAdd y.1)))
          have hae : a = powP y := by simpa [powP, hy] using congrArg SemidirectProduct.left ha
          exact ⟨Subgroup.mem_center_iff.mpr fun _ => by ext <;> simp [mul_comm],
            by simpa [hae] using congrArg SemidirectProduct.right ha,
            fun x => hfix ⟨x⟩ ⟨powP y, ⟨y, rfl⟩⟩⟩
        exact ⟨le_antisymm hle (card_ann_ge eB hKcard hKle), fun x =>
          (mem_ann_transport eB (x ^ p)).mp (by rw [map_pow]; exact hKle ⟨eB x, rfl⟩)⟩
  have : S.annihilator.Normal := ann_normal S
  have : (annCirc S).Normal := ⟨fun _ hn g => by
    rw [Subgroup.mem_center_iff.mp (annCirc_le_center S hn) g, mul_inv_cancel_right]; exact hn⟩
  exact ⟨hcore.1, hcore.2, comm_mem_of_card_p S.annihilator hB hcore.1,
    fun a b => comm_mem_of_card_p (annCirc S) hC (hcardAC.trans hcore.1) ⟨a⟩ ⟨b⟩⟩

/-! ### Two generators and coordinates modulo `Ann(B)` -/

private structure BasisData (p : ℕ) [Fact p.Prime] (S : SkewBrace B) where
  a : B
  b : B
  c1 : B → ZMod p
  c2 : B → ZMod p
  c1_mul : ∀ u v, c1 (u * v) = c1 u + c1 v
  c2_mul : ∀ u v, c2 (u * v) = c2 u + c2 v
  c1_a : c1 a = 1
  c2_a : c2 a = 0
  c1_b : c1 b = 0
  c2_b : c2 b = 1
  mem_ann : ∀ {u}, u ∈ S.annihilator ↔ c1 u = 0 ∧ c2 u = 0
  eq_iff : ∀ {u v}, u⁻¹ * v ∈ S.annihilator ↔ c1 u = c1 v ∧ c2 u = c2 v
  decomp : ∀ u, ∃ z ∈ S.annihilator, u = a ^ (c1 u).val * b ^ (c2 u).val * z
  lam_a : ∀ u, u⁻¹ * S.lambdaFun a u ∈ S.annihilator
  lam_on_a : ∀ x, a⁻¹ * S.lambdaFun x a ∈ S.annihilator
  c1_lam : ∀ x u, c1 (S.lambdaFun x u) = c1 u + c1 (S.lambdaFun x b) * c2 u
  c2_lam : ∀ x u, c2 (S.lambdaFun x u) = c2 u

private theorem exists_basisData {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p)
    (hB : Nat.card B = p ^ 3) (hne : IsEmpty (CircElem S ≃* B)) : Nonempty (BasisData p S) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (CircElem S) := finite_circ
  have hC : Nat.card (CircElem S) = p ^ 3 := card_circ.trans hB
  obtain ⟨hAcard, hApow, _, hcommC⟩ := ann_structure hp hB hne
  have : S.annihilator.Normal := ann_normal S; let A := S.annihilator
  let π := QuotientGroup.mk' A
  have hQcard : Nat.card (B ⧸ A) = p ^ 2 := card_quot_sq A hB hAcard
  have hQcomm : ∀ x y : B ⧸ A, x * y = y * x :=
    isMulCommutative_iff.mp (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hQcard)
  have hQpow : ∀ x : B ⧸ A, x ^ p = 1 := fun x => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff _).mpr (hApow u)
  let qLam (x : B) : B ⧸ A →* B ⧸ A := QuotientGroup.map A A (S.lambdaAut x).toMonoidHom
    (fun z hz => by change S.lambdaAut x z ∈ A; rw [hz.2.2]; exact hz)
  let : MulAction (CircElem S) (B ⧸ A) :=
    { smul := fun x q => qLam x.val q
      one_smul := fun q => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        change π (S.lambdaAut S.circOne u) = π u; rw [S.lambdaAut_circOne]; rfl
      mul_smul := fun x y q => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        change π (S.lambdaAut (S.circ x.val y.val) u) = π (S.lambdaAut x.val (S.lambdaAut y.val u))
        rw [S.lambdaAut_circ]; rfl }
  obtain ⟨qa, hqafix, hqa_ne⟩ :=
    (IsPGroup.of_card hC).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      (B ⧸ A) (by rw [hQcard]; exact dvd_pow_self p two_ne_zero) (fun x => map_one (qLam x.val))
  obtain ⟨a, ha_eq⟩ := QuotientGroup.mk_surjective qa
  replace ha_eq : π a = qa := ha_eq
  have hlam_on_a : ∀ x, a⁻¹ * S.lambdaFun x a ∈ A := fun x =>
    QuotientGroup.eq.mp (by rw [ha_eq]; exact (hqafix ⟨x⟩).symm : π a = qLam x (π a))
  have hlam_a : ∀ u, u⁻¹ * S.lambdaFun a u ∈ A := fun u => by
    have hceq : S.circ a u = S.circComm a u * S.circ u a := by
      rw [← circ_annL (hcommC a u)]
      exact congrArg CircElem.val (by rw [commutatorElement_def]; group :
        (⟨a⟩ : CircElem S) * ⟨u⟩ = ⁅(⟨a⟩ : CircElem S), ⟨u⟩⁆ * (⟨u⟩ * ⟨a⟩))
    have hmk : π (S.circ a u) = π (S.circ u a) := by
      rw [hceq, map_mul,
        show π (S.circComm a u) = 1 from (QuotientGroup.eq_one_iff _).mpr (hcommC a u), one_mul]
    rw [circ_eq, circ_eq, lambdaAut_apply, lambdaAut_apply, map_mul, map_mul,
      show π (S.lambdaFun u a) = π a from (QuotientGroup.eq.mpr (hlam_on_a u)).symm,
      hQcomm (π u)] at hmk
    exact QuotientGroup.eq.mp (mul_left_cancel hmk).symm
  have hord_a : orderOf (π a) = p := orderOf_eq_prime (hQpow _) (by rw [ha_eq]; exact hqa_ne.symm)
  obtain ⟨qb, hqb⟩ : ∃ qb : B ⧸ A, qb ∉ Subgroup.zpowers (π a) := by
    by_contra h; push Not at h
    have hc : Nat.card (Subgroup.zpowers (π a)) = Nat.card (⊤ : Subgroup (B ⧸ A)) := by
      rw [(Subgroup.eq_top_iff' _).mpr h]
    rw [Nat.card_zpowers, hord_a, Subgroup.card_top, hQcard] at hc
    have : 1 < p := (Fact.out : p.Prime).one_lt; nlinarith
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
  have hpow_add : ∀ (q : B ⧸ A) (x y : ZMod p), q ^ (x + y).val = q ^ x.val * q ^ y.val :=
    fun q x y => by
      rw [← zpow_natCast q x.val, ← zpow_natCast q y.val, ← zpow_add, zpow_eq_pow_zmod (hQpow q)]
      simp
  let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* B ⧸ A :=
    ⟨⟨fun xy => (π a) ^ (toAdd xy.1).val * (π b) ^ (toAdd xy.2).val, by simp⟩, fun x y => by
      change (π a) ^ (toAdd x.1 + toAdd y.1).val * (π b) ^ (toAdd x.2 + toAdd y.2).val = _
      rw [hpow_add, hpow_add, mul_assoc, ← mul_assoc ((π a) ^ (toAdd y.1).val),
        hQcomm ((π a) ^ (toAdd y.1).val), mul_assoc, ← mul_assoc]⟩
  have hφinj : Function.Injective φ := (injective_iff_map_eq_one _).mpr fun ⟨x, y⟩ hxy => by
    have hy0 : toAdd y = 0 := by
      by_contra hne0
      have h2 : (π a) ^ ((toAdd x).val * (toAdd y)⁻¹.val) *
          (π b) ^ ((toAdd y).val * (toAdd y)⁻¹.val) = 1 := by
        simpa [φ, Commute.mul_pow (hQcomm _ _), ← pow_mul] using
          congrArg (· ^ (toAdd y)⁻¹.val) hxy
      have h3 : (π b) ^ ((toAdd y).val * (toAdd y)⁻¹.val) = π b := by
        rw [← zpow_natCast, zpow_eq_pow_zmod (hQpow _)]
        simp [mul_comm (toAdd y), inv_mul_cancel₀ hne0, ZMod.val_one p]
      rw [h3] at h2
      refine hqb ⟨-((toAdd x).val * (toAdd y)⁻¹.val : ℤ), ?_⟩
      change (π a) ^ (-((toAdd x).val * (toAdd y)⁻¹.val : ℤ)) = π b
      rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]; exact (eq_inv_of_mul_eq_one_right h2).symm
    have hx0 : toAdd x = 0 := by
      have hdvd : orderOf (π a) ∣ (toAdd x).val :=
        orderOf_dvd_iff_pow_eq_one.mpr (by simpa [φ, hy0] using hxy)
      rw [hord_a] at hdvd
      exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _))
    exact Prod.ext (toAdd.injective (by simpa using hx0)) (toAdd.injective (by simpa using hy0))
  let eQ : B ⧸ A ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    (MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨hφinj, by rw [Nat.card_prod, hQcard]; simp [sq]⟩)).symm
  let c1 : B → ZMod p := fun u => toAdd (eQ (π u)).1
  let c2 : B → ZMod p := fun u => toAdd (eQ (π u)).2
  have heq_iff : ∀ {u v}, u⁻¹ * v ∈ A ↔ c1 u = c1 v ∧ c2 u = c2 v := fun {u v} => by
    rw [← QuotientGroup.eq, ← eQ.apply_eq_iff_eq, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨congrArg toAdd h1, congrArg toAdd h2⟩,
      fun ⟨h1, h2⟩ => ⟨toAdd.injective h1, toAdd.injective h2⟩⟩
  have heQa : eQ (π a) = (ofAdd 1, 1) := eQ.symm.injective <| by
    rw [MulEquiv.symm_apply_apply]; change π a = (π a) ^ (1 : ZMod p).val * (π b) ^ (0 : ZMod p).val
    simp [ZMod.val_one p]
  have heQb : eQ (π b) = (1, ofAdd 1) := eQ.symm.injective <| by
    rw [MulEquiv.symm_apply_apply]; change π b = (π a) ^ (0 : ZMod p).val * (π b) ^ (1 : ZMod p).val
    simp [ZMod.val_one p]
  have hmk : ∀ u, π u = (π a) ^ (c1 u).val * (π b) ^ (c2 u).val :=
    fun u => (eQ.symm_apply_apply (π u)).symm
  have hqLam : ∀ x u, c1 (S.lambdaFun x u) = c1 u + c1 (S.lambdaFun x b) * c2 u ∧
      c2 (S.lambdaFun x u) = c2 (S.lambdaFun x b) * c2 u := fun x u => by
    have hq := congrArg (fun q => eQ (qLam x q)) (hmk u)
    change eQ (π (S.lambdaFun x u)) = eQ (qLam x ((π a) ^ (c1 u).val * (π b) ^ (c2 u).val)) at hq
    rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow,
      show qLam x (π a) = π a from (QuotientGroup.eq.mpr (hlam_on_a x)).symm, heQa] at hq
    have h1 := congrArg (fun p => toAdd p.1) hq; have h2 := congrArg (fun p => toAdd p.2) hq
    change c1 (S.lambdaFun x u) =
      (c1 u).val • (1 : ZMod p) + (c2 u).val • c1 (S.lambdaFun x b) at h1
    change c2 (S.lambdaFun x u) =
      (c1 u).val • (0 : ZMod p) + (c2 u).val • c2 (S.lambdaFun x b) at h2
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_zero, zero_add] at h1 h2
    exact ⟨by rw [h1, mul_comm], by rw [h2, mul_comm]⟩
  have hc2_lam_b : ∀ x, c2 (S.lambdaFun x b) = 1 := fun x => by
    set t := c2 (S.lambdaFun x b)
    have hiter : ∀ n : ℕ, c2 (((S.lambdaAut x) ^ n) b) = t ^ n := fun n => by
      induction n with
      | zero => simp [c2, heQb]
      | succ n ih => rw [pow_succ', MulAut.mul_apply, lambdaAut_apply, (hqLam x _).2, ih, pow_succ']
    have hpowp3 : (S.lambdaAut x) ^ (p ^ 3) = 1 := by
      change (lambdaHomCirc S ⟨x⟩) ^ (p ^ 3) = 1; rw [← map_pow, ← hC, pow_card_eq_one', map_one]
    have ht1 : t ^ (p ^ 3) = 1 := by
      have := hiter (p ^ 3); rw [hpowp3, MulAut.one_apply] at this; simpa [c2, heQb] using this.symm
    have htp : t ^ p = t := ZMod.pow_card t
    exact (by rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, htp, htp, htp] :
      t ^ (p ^ 3) = t).symm.trans ht1
  refine ⟨⟨a, b, c1, c2, fun u v => by simp [c1, map_mul], fun u v => by simp [c2, map_mul],
    by simp [c1, heQa], by simp [c2, heQa], by simp [c1, heQb], by simp [c2, heQb],
    fun {u} => by rw [← one_mul u, ← inv_one, heq_iff]; simp [c1, c2, eq_comm], heq_iff,
    fun u => ⟨(a ^ (c1 u).val * b ^ (c2 u).val)⁻¹ * u,
      QuotientGroup.eq.mp (show π _ = π u by
        rw [map_mul, map_pow, map_pow]; exact (hmk u).symm), by group⟩,
    hlam_a, hlam_on_a, fun x u => (hqLam x u).1,
    fun x u => by rw [(hqLam x u).2, hc2_lam_b, one_mul]⟩⟩

/-! ### Key commutator formulas and `existsUnique_isDual` -/

private theorem twistForm_annL {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (ω : TwistForm S) {z : B} (hz : z ∈ S.annihilator) (w : B) :
    ω.toFun z w = 1 := by
  by_cases h0 : ∀ u v, ω.toFun u v = 1
  · exact h0 z w
  push Not at h0; obtain ⟨u, v, huv⟩ := h0
  let z1 : S.annihilator := ⟨ω.toFun u v, ω.mem_annihilator u v⟩
  have hord := orderOf_eq_prime (by rw [← hA]; exact pow_card_eq_one' : z1 ^ p = 1)
    (fun h => huv (congrArg Subtype.val h))
  have htop := Subgroup.eq_top_of_card_eq (Subgroup.zpowers z1) (by rw [Nat.card_zpowers, hord, hA])
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (show (⟨z, hz⟩ : S.annihilator) ∈ _ by rw [htop]; trivial)
  have hzk : (ω.toFun u v) ^ k = z := by simpa [z1] using congrArg Subtype.val hk
  let f := MonoidHom.mk' (fun x => ω.toFun x w) (fun x y => ω.map_mul_left x y w)
  change f z = 1; rw [← hzk, map_zpow]; change (ω.toFun (ω.toFun u v) w) ^ k = 1
  rw [ω.map_map, one_zpow]

private theorem twistForm_annR {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (ω : TwistForm S) {z : B} (hz : z ∈ S.annihilator) (u : B) :
    ω.toFun u z = 1 := by rw [ω.antisymm, twistForm_annL hA ω hz, inv_one]

private theorem twistForm_eq_basis {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (D : BasisData p S) (ω : TwistForm S) (u v : B) :
    ω.toFun u v = ω.toFun D.a D.b ^ (D.c1 u * D.c2 v - D.c1 v * D.c2 u).val := by
  have hL : ∀ x y (n : ℕ), ω.toFun (x ^ n) y = ω.toFun x y ^ n := fun x y n =>
    map_pow (MonoidHom.mk' (fun t => ω.toFun t y) (fun s t => ω.map_mul_left s t y)) x n
  have hR : ∀ x y (n : ℕ), ω.toFun x (y ^ n) = ω.toFun x y ^ n := fun x y n =>
    map_pow (MonoidHom.mk' (fun t => ω.toFun x t) (fun s t => ω.map_mul_right x s t)) y n
  obtain ⟨zu, hzu, hu⟩ := D.decomp u; obtain ⟨zv, hzv, hv⟩ := D.decomp v
  nth_rw 1 [hu]; nth_rw 1 [hv]
  rw [ω.map_mul_left, twistForm_annL hA ω hzu, mul_one,
    ω.map_mul_right, twistForm_annR hA ω hzv, mul_one,
    ω.map_mul_left, ω.map_mul_right, ω.map_mul_right, hL, hL, hL, hL, hR, hR, hR, hR,
    ω.map_self, ω.map_self, one_pow, one_pow, one_pow, one_pow, one_mul, mul_one,
    ω.antisymm D.b D.a, ← pow_mul, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_natCast,
    ← zpow_neg, ← zpow_add]
  have habp : ω.toFun D.a D.b ^ p = 1 := by
    have := pow_card_eq_one' (G := S.annihilator) (x := ⟨ω.toFun D.a D.b, ω.mem_annihilator _ _⟩)
    rw [hA] at this; exact congrArg Subtype.val this
  rw [zpow_eq_pow_zmod habp]; congr 2; push_cast; simp [sub_eq_add_neg, mul_comm]

private theorem twist_comm_eq {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (hcomm : ∀ a b : B, ⁅a, b⁆ ∈ S.annihilator)
    (ω : TwistForm S) (u v : Twist ω) :
    ⁅u, v⁆ = ⟨⁅u.val, v.val⁆ * ω.toFun u.val v.val * ω.toFun u.val v.val⟩ := by
  set z := ⁅u.val, v.val⁆ * ω.toFun u.val v.val * ω.toFun u.val v.val
  have hz : z ∈ S.annihilator :=
    mul_mem (mul_mem (hcomm u.val v.val) (ω.mem_annihilator _ _)) (ω.mem_annihilator _ _)
  have hmul : (⟨z⟩ : Twist ω) * (v * u) = u * v := Twist.ext <| by
    rw [Twist.val_mul, Twist.val_mul, Twist.val_mul, twistForm_annL hA ω hz, mul_one,
      ω.antisymm v.val u.val,
      show z * (v.val * u.val * (ω.toFun u.val v.val)⁻¹) =
        (⁅u.val, v.val⁆ * (ω.toFun u.val v.val * ω.toFun u.val v.val)) *
          ((v.val * u.val) * (ω.toFun u.val v.val)⁻¹) by simp [z, mul_assoc],
      mul_ann_mul (mul_mem (ω.mem_annihilator _ _) (ω.mem_annihilator _ _))]
    simp [commutatorElement_def, mul_assoc]
  exact (mul_right_cancel (b := v * u) (by rw [hmul, commutatorElement_def]; group)).symm

private theorem twist_circComm_eq {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (hcommC : ∀ a b : B, S.circComm a b ∈ S.annihilator)
    (ω : TwistForm S) (u v : B) :
    (⁅(⟨⟨u⟩⟩ : CircElem (twist ω)), ⟨⟨v⟩⟩⁆ : CircElem (twist ω)).val.val =
      S.circComm u v * ω.toFun u (S.lambdaFun u v) * (ω.toFun v (S.lambdaFun v u))⁻¹ := by
  set z := S.circComm u v * ω.toFun u (S.lambdaFun u v) * (ω.toFun v (S.lambdaFun v u))⁻¹
  have hz : z ∈ S.annihilator :=
    mul_mem (mul_mem (hcommC u v) (ω.mem_annihilator _ _)) (inv_mem (ω.mem_annihilator _ _))
  have hct : ∀ x y : B, ((⟨⟨x⟩⟩ : CircElem (twist ω)) * ⟨⟨y⟩⟩).val.val =
      S.circ x y * ω.toFun x (S.lambdaFun x y) := fun x y => by
    change ((⟨x⟩ : Twist ω) * ⟨S.lambdaFun x y⟩).val = _
    rw [Twist.val_mul, circ_eq, lambdaAut_apply]
  have hmul : (⟨⟨z⟩⟩ : CircElem (twist ω)) * (⟨⟨v⟩⟩ * ⟨⟨u⟩⟩) = ⟨⟨u⟩⟩ * ⟨⟨v⟩⟩ :=
    CircElem.ext <| Twist.ext <| by
      rw [hct, circ_annL hz, twistForm_annL hA ω hz, mul_one, hct, hct,
        show z * (S.circ v u * ω.toFun v (S.lambdaFun v u)) =
          (S.circComm u v * (ω.toFun u (S.lambdaFun u v) * (ω.toFun v (S.lambdaFun v u))⁻¹)) *
            (S.circ v u * ω.toFun v (S.lambdaFun v u)) by simp [z, mul_assoc],
        mul_ann_mul (mul_mem (ω.mem_annihilator _ _) (inv_mem (ω.mem_annihilator _ _))),
        mul_assoc (ω.toFun u _), inv_mul_cancel, mul_one, ← circ_annL (hcommC u v)]
      congr 1; exact congrArg CircElem.val (by rw [commutatorElement_def]; group :
        (⁅(⟨u⟩ : CircElem S), (⟨v⟩ : CircElem S)⁆ : CircElem S) * ((⟨v⟩ : CircElem S) * ⟨u⟩) =
          (⟨u⟩ : CircElem S) * ⟨v⟩)
  exact congrArg (fun x => x.val.val) (mul_right_cancel
    (b := (⟨⟨v⟩⟩ : CircElem (twist ω)) * ⟨⟨u⟩⟩) (by rw [hmul, commutatorElement_def]; group) :
      (⟨⟨z⟩⟩ : CircElem (twist ω)) =
        ⁅(⟨⟨u⟩⟩ : CircElem (twist ω)), (⟨⟨v⟩⟩ : CircElem (twist ω))⁆).symm

private theorem twist_circComm_ab {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (hcommC : ∀ a b : B, S.circComm a b ∈ S.annihilator)
    (D : BasisData p S) (ω : TwistForm S) :
    (⁅(⟨⟨D.a⟩⟩ : CircElem (twist ω)), ⟨⟨D.b⟩⟩⁆ : CircElem (twist ω)).val.val =
      S.circComm D.a D.b * ω.toFun D.a D.b * ω.toFun D.a D.b := by
  rw [twist_circComm_eq hA hcommC ω D.a D.b,
    show S.lambdaFun D.a D.b = D.b * (D.b⁻¹ * S.lambdaFun D.a D.b) by group,
    show S.lambdaFun D.b D.a = D.a * (D.a⁻¹ * S.lambdaFun D.b D.a) by group,
    ω.map_mul_right, twistForm_annR hA ω (D.lam_a D.b), mul_one,
    ω.map_mul_right, twistForm_annR hA ω (D.lam_on_a D.b), mul_one,
    ω.antisymm D.b D.a, inv_inv]

private theorem comm_mulL {G : Type*} [Group G] (hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G)
    (x y z : G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [show ⁅x * y, z⁆ = x * ⁅y, z⁆ * (z * x⁻¹ * z⁻¹) by simp [commutatorElement_def, mul_assoc],
    Subgroup.mem_center_iff.mp (hc y z) x, mul_assoc ⁅y, z⁆,
    show x * (z * x⁻¹ * z⁻¹) = ⁅x, z⁆ by simp [commutatorElement_def, mul_assoc],
    ← Subgroup.mem_center_iff.mp (hc y z)]

private theorem comm_mulR {G : Type*} [Group G] (hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G)
    (x y z : G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [show ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) by simp [commutatorElement_def, mul_assoc],
    Subgroup.mem_center_iff.mp (hc x z) y]; simp [mul_assoc]

private theorem comm_of_gen {G : Type*} [Group G] (hc : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G)
    (a b : G) (hab : ⁅a, b⁆ = 1)
    (hgen : ∀ u : G, ∃ i j : ℕ, ∃ z ∈ Subgroup.center G, u = a ^ i * b ^ j * z) :
    ∀ u v : G, u * v = v * u := fun u v => by
  have hL := comm_mulL hc; have hR := comm_mulR hc
  have hpowL : ∀ x y : G, ∀ n : ℕ, ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := fun x y n =>
    map_pow (MonoidHom.mk' (fun t => ⁅t, y⁆) (fun s t => hL s t y)) x n
  have hpowR : ∀ x y : G, ∀ n : ℕ, ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := fun x y n =>
    map_pow (MonoidHom.mk' (fun t => ⁅x, t⁆) (fun s t => hR x s t)) y n
  have hba := commutatorElement_eq_one_iff_mul_comm.mpr
    (commutatorElement_eq_one_iff_mul_comm.mp hab).symm
  obtain ⟨i, j, z1, hz1, rfl⟩ := hgen u; obtain ⟨i', j', z2, hz2, rfl⟩ := hgen v
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [hL, show ⁅z1, a ^ i' * b ^ j' * z2⁆ = 1 by
      rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp hz1]; group,
    mul_one, hR, show ⁅a ^ i * b ^ j, z2⁆ = 1 by
      rw [commutatorElement_def, Subgroup.mem_center_iff.mp hz2]; group,
    mul_one, hL, hR, hR, hpowL, hpowL, hpowL, hpowL, hpowR, hpowR, hpowR, hpowR,
    commutatorElement_self, commutatorElement_self, hab, hba]; simp

private theorem decomp_twist {p : ℕ} [Fact p.Prime] [Finite B]
    (hA : Nat.card S.annihilator = p) (D : BasisData p S) (ω : TwistForm S)
    (u : CircElem (twist ω)) :
    ∃ i j : ℕ, ∃ z ∈ Subgroup.center (CircElem (twist ω)),
      u = (⟨⟨D.a⟩⟩ : CircElem (twist ω)) ^ i * (⟨⟨D.b⟩⟩ : CircElem (twist ω)) ^ j * z := by
  let c2H : CircElem (twist ω) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => ofAdd (D.c2 x.val.val)) fun x y => by
      change ofAdd (D.c2 (x.val.val * S.lambdaFun x.val.val y.val.val *
        ω.toFun x.val.val (S.lambdaFun x.val.val y.val.val))) = ofAdd (D.c2 _ + D.c2 _)
      rw [D.c2_mul, D.c2_mul, D.c2_lam, (D.mem_ann.mp (ω.mem_annihilator _ _)).2, add_zero]
  have hc1_a : ∀ y : CircElem (twist ω),
      D.c1 ((⟨⟨D.a⟩⟩ : CircElem (twist ω)) * y).val.val = 1 + D.c1 y.val.val := fun y => by
    change D.c1 (D.a * S.lambdaFun D.a y.val.val * ω.toFun D.a (S.lambdaFun D.a y.val.val)) = _
    have h1 : S.lambdaFun D.a y.val.val = y.val.val * (y.val.val⁻¹ * S.lambdaFun D.a y.val.val) :=
      by group
    rw [D.c1_mul, D.c1_mul, D.c1_a, (D.mem_ann.mp (ω.mem_annihilator _ _)).1, add_zero,
      h1, D.c1_mul, (D.mem_ann.mp (D.lam_a _)).1, add_zero]
  have hc1_ap : ∀ (i : ℕ) (y : CircElem (twist ω)),
      D.c1 (((⟨⟨D.a⟩⟩ : CircElem (twist ω)) ^ i) * y).val.val = i + D.c1 y.val.val := fun i y => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, hc1_a, ih]; push_cast; ring
  set j := (D.c2 u.val.val).val
  set w : CircElem (twist ω) := (⟨⟨D.b⟩⟩ : CircElem (twist ω)) ^ j
  set i := (D.c1 u.val.val - D.c1 w.val.val).val
  set v : CircElem (twist ω) := (⟨⟨D.a⟩⟩ : CircElem (twist ω)) ^ i * w
  have hzB : v.val.val⁻¹ * u.val.val ∈ S.annihilator := D.eq_iff.mpr
    ⟨by rw [hc1_ap, ZMod.natCast_zmod_val, sub_add_cancel],
     by change toAdd (c2H v) = _
        simp [v, w, j, c2H, map_mul, map_pow, D.c2_a, D.c2_b, nsmul_eq_mul]⟩
  refine ⟨i, j, ⟨⟨v.val.val⁻¹ * u.val.val⟩⟩,
    annCirc_le_center (twist ω) (mem_annihilator_twist ω hzB (twistForm_annL hA ω hzB)),
    CircElem.ext <| Twist.ext ?_⟩
  change u.val.val = (v.val * ⟨S.lambdaFun v.val.val (v.val.val⁻¹ * u.val.val)⟩).val
  rw [Twist.val_mul]; dsimp only
  rw [← S.lambdaAut_apply, hzB.2.2, twistForm_annR hA ω hzB, mul_one, mul_inv_cancel_left]

private theorem twistForm_ext {ω₁ ω₂ : TwistForm S} (h : ∀ u v, ω₁.toFun u v = ω₂.toFun u v) :
    ω₁ = ω₂ := by cases ω₁; cases ω₂; congr; funext u v; exact h u v

private def zeroForm (S : SkewBrace B) : TwistForm S :=
  ⟨fun _ _ => 1, fun _ _ => one_mem _, fun _ _ _ => by simp, fun _ _ _ => by simp,
   fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

section
variable {p : ℕ} [Fact p.Prime] [Finite B] (hp : 3 < p) (hB : Nat.card B = p ^ 3)
  (hne : IsEmpty (CircElem S ≃* B))
include hp hB hne

/-- Proposition 8.3: a skew brace of order `p³` with two non-isomorphic groups has a unique dual
form. -/
theorem existsUnique_isDual : ∃! ω : TwistForm S, ω.IsDual := by
  have hodd : Odd (Nat.card B) := by
    rw [hB]; exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  obtain ⟨hA, _, hcommB, hcommC⟩ := ann_structure hp hB hne
  obtain ⟨D⟩ := exists_basisData hp hB hne
  rcases one_comm hp hB hne with ⟨hncB, hcommC0⟩ | ⟨hcommB0, hncC⟩
  · let ω₀ : TwistForm S :=
      { toFun := fun u v => (half ⁅u, v⁆)⁻¹
        mem_annihilator := fun u v => inv_mem (half_mem_ann (hcommB u v))
        map_mul_left := fun u v w => by
          rw [comm_mulL (fun x y => (hcommB x y).1), half_inv_mul (hcommB u w) (hcommB v w)]
        map_mul_right := fun u v w => by
          rw [comm_mulR (fun x y => (hcommB x y).1), half_inv_mul (hcommB u v) (hcommB u w)]
        map_self := fun u => by simp [commutatorElement_self, half]
        map_map := fun u v w => by
          have hz := inv_mem (half_mem_ann (hcommB u v))
          rw [show ⁅(half ⁅u, v⁆)⁻¹, w⁆ = 1 by rw [commutatorElement_def, ← ann_mul_comm hz]; group]
          simp [half]
        map_lambda := fun a u v => by
          rw [← S.lambdaAut_apply, ← S.lambdaAut_apply, ← map_commutatorElement, (hcommB u v).2.2] }
    refine ⟨ω₀, ⟨fun _ u v => commutatorElement_eq_one_iff_mul_comm.mp ?_,
      fun h => (h hcommC0).elim⟩, fun ω hω => twistForm_ext fun u v => eq_of_sq_eq hodd ?_⟩
    · rw [twist_comm_eq hA hcommB ω₀ u v]; apply Twist.ext
      change ⁅u.val, v.val⁆ * (half ⁅u.val, v.val⁆)⁻¹ * (half ⁅u.val, v.val⁆)⁻¹ = 1
      rw [mul_assoc, ← mul_inv_rev, half_mul_half hodd, mul_inv_cancel]
    · have hc1 := commutatorElement_eq_one_iff_mul_comm.mpr (hω.1 hncB ⟨u⟩ ⟨v⟩)
      rw [twist_comm_eq hA hcommB ω ⟨u⟩ ⟨v⟩] at hc1
      have h1 : ⁅u, v⁆ * (ω.toFun u v * ω.toFun u v) = 1 := by
        have := congrArg Twist.val hc1; change ⁅u, v⁆ * ω.toFun u v * ω.toFun u v = 1 at this
        simpa [mul_assoc] using this
      rw [eq_inv_of_mul_eq_one_right h1]
      change ⁅u, v⁆⁻¹ = (half ⁅u, v⁆)⁻¹ * (half ⁅u, v⁆)⁻¹
      rw [← mul_inv_rev, half_mul_half hodd]
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    set z0 : B := (half (S.circComm D.a D.b))⁻¹
    have hz0 : z0 ∈ S.annihilator := inv_mem (half_mem_ann (hcommC D.a D.b))
    have hz0p : z0 ^ p = 1 := by
      have := pow_card_eq_one' (G := S.annihilator) (x := ⟨z0, hz0⟩)
      rw [hA] at this; exact congrArg Subtype.val this
    have hz0_add : ∀ x y : ZMod p, z0 ^ (x + y).val = z0 ^ x.val * z0 ^ y.val := fun x y => by
      rw [← zpow_natCast z0 x.val, ← zpow_natCast z0 y.val, ← zpow_add, zpow_eq_pow_zmod hz0p]; simp
    let ω₀ : TwistForm S :=
      { toFun := fun u v => z0 ^ (D.c1 u * D.c2 v - D.c1 v * D.c2 u).val
        mem_annihilator := fun _ _ => pow_mem hz0 _
        map_mul_left := fun u v w => by
          rw [D.c1_mul, D.c2_mul,
            show (D.c1 u + D.c1 v) * D.c2 w - D.c1 w * (D.c2 u + D.c2 v) =
              (D.c1 u * D.c2 w - D.c1 w * D.c2 u) + (D.c1 v * D.c2 w - D.c1 w * D.c2 v) by ring,
            hz0_add]
        map_mul_right := fun u v w => by
          rw [D.c1_mul, D.c2_mul,
            show D.c1 u * (D.c2 v + D.c2 w) - (D.c1 v + D.c1 w) * D.c2 u =
              (D.c1 u * D.c2 v - D.c1 v * D.c2 u) + (D.c1 u * D.c2 w - D.c1 w * D.c2 u) by ring,
            hz0_add]
        map_self := fun u => by simp
        map_map := fun u v w => by
          have hz := pow_mem hz0 (D.c1 u * D.c2 v - D.c1 v * D.c2 u).val
          rw [(D.mem_ann.mp hz).1, (D.mem_ann.mp hz).2]; simp
        map_lambda := fun a u v => by
          rw [D.c1_lam a u, D.c1_lam a v, D.c2_lam, D.c2_lam]; congr 2; ring }
    have hω₀ab : ω₀.toFun D.a D.b = z0 := by
      change z0 ^ (D.c1 D.a * D.c2 D.b - D.c1 D.b * D.c2 D.a).val = z0
      simp [D.c1_a, D.c2_a, D.c1_b, D.c2_b, ZMod.val_one p]
    refine ⟨ω₀, ⟨fun h => (h hcommB0).elim, fun _ => ?_⟩, fun ω hω => ?_⟩
    · refine comm_of_gen (fun x y => ?_) ⟨⟨D.a⟩⟩ ⟨⟨D.b⟩⟩ ?_ (decomp_twist hA D ω₀)
      · have hmem : (⁅x, y⁆ : CircElem (twist ω₀)).val.val ∈ S.annihilator := by
          rw [twist_circComm_eq hA hcommC ω₀ x.val.val y.val.val]
          exact mul_mem (mul_mem (hcommC _ _) (ω₀.mem_annihilator _ _))
            (inv_mem (ω₀.mem_annihilator _ _))
        exact annCirc_le_center (twist ω₀)
          (mem_annihilator_twist ω₀ hmem (twistForm_annL hA ω₀ hmem))
      · apply CircElem.ext; apply Twist.ext
        rw [twist_circComm_ab hA hcommC D ω₀, hω₀ab, mul_assoc]
        change S.circComm D.a D.b *
          ((half (S.circComm D.a D.b))⁻¹ * (half (S.circComm D.a D.b))⁻¹) = 1
        rw [← mul_inv_rev, half_mul_half hodd, mul_inv_cancel]
    · have hab : ω.toFun D.a D.b = ω₀.toFun D.a D.b := eq_of_sq_eq hodd <| by
        have hc1 :
            (⁅(⟨⟨D.a⟩⟩ : CircElem (twist ω)), ⟨⟨D.b⟩⟩⁆ : CircElem (twist ω)).val.val = 1 := by
          rw [commutatorElement_eq_one_iff_mul_comm.mpr (hω.2 hncC ⟨⟨D.a⟩⟩ ⟨⟨D.b⟩⟩)]; rfl
        rw [twist_circComm_ab hA hcommC D ω] at hc1
        rw [eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hc1 :
          S.circComm D.a D.b * (ω.toFun D.a D.b * ω.toFun D.a D.b) = 1), hω₀ab]
        change (S.circComm D.a D.b)⁻¹ =
          (half (S.circComm D.a D.b))⁻¹ * (half (S.circComm D.a D.b))⁻¹
        rw [← mul_inv_rev, half_mul_half hodd]
      exact twistForm_ext fun u v => by
        rw [twistForm_eq_basis hA D ω u v, twistForm_eq_basis hA D ω₀ u v, hab]

private theorem isDual_comm_iff {ω : TwistForm S} (hω : ω.IsDual) :
    ((∀ u v : Twist ω, u * v = v * u) ↔ ¬ ∀ a b : B, a * b = b * a) ∧
      ((∀ u v : CircElem (twist ω), u * v = v * u) ↔ ¬ ∀ a b : CircElem S, a * b = b * a) := by
  obtain ⟨hA, _, hcommB, hcommC⟩ := ann_structure hp hB hne
  obtain ⟨D⟩ := exists_basisData hp hB hne
  rcases one_comm hp hB hne with ⟨hncB, hcommC0⟩ | ⟨hcommB0, hncC⟩
  · have hab_ne : ⁅D.a, D.b⁆ ≠ 1 := fun h1 => hncB <|
      comm_of_gen (fun x y => (hcommB x y).1) D.a D.b h1
        (fun u => by obtain ⟨z, hz, hu⟩ := D.decomp u; exact ⟨_, _, z, hz.1, hu⟩)
    have hc1 := commutatorElement_eq_one_iff_mul_comm.mpr (hω.1 hncB ⟨D.a⟩ ⟨D.b⟩)
    rw [twist_comm_eq hA hcommB ω ⟨D.a⟩ ⟨D.b⟩] at hc1
    have h1 := congrArg Twist.val hc1
    change ⁅D.a, D.b⁆ * ω.toFun D.a D.b * ω.toFun D.a D.b = 1 at h1
    have hsq := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h1)
    have hncTC : ¬ ∀ u v : CircElem (twist ω), u * v = v * u := fun hc => by
      have h2 : (⁅(⟨⟨D.a⟩⟩ : CircElem (twist ω)), ⟨⟨D.b⟩⟩⁆ : CircElem (twist ω)).val.val = 1 := by
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hc ⟨⟨D.a⟩⟩ ⟨⟨D.b⟩⟩)]; rfl
      rw [twist_circComm_ab hA hcommC D ω, mul_assoc, hsq,
        show S.circComm D.a D.b = 1 by
          change (⁅(⟨D.a⟩ : CircElem S), ⟨D.b⟩⁆ : CircElem S).val = 1
          rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcommC0 _ _)]; exact S.circOne_eq_one,
        one_mul, inv_eq_one] at h2
      exact hab_ne h2
    exact ⟨⟨fun _ => hncB, fun _ => hω.1 hncB⟩,
      ⟨fun h => (hncTC h).elim, fun h => (h hcommC0).elim⟩⟩
  · let e0 : CircElem S ≃* CircElem (twist (zeroForm S)) :=
      MulEquiv.mk ⟨fun x => ⟨⟨x.val⟩⟩, fun x => ⟨x.val.val⟩, fun _ => rfl, fun _ => rfl⟩
        fun x y => CircElem.ext <| Twist.ext <| by
          change S.circ x.val y.val = x.val * S.lambdaFun x.val y.val * 1
          rw [mul_one, circ_eq, lambdaAut_apply]
    have hkab_ne : S.circComm D.a D.b ≠ 1 := fun h1 => hncC <| by
      rw [isComm_iff e0]
      refine comm_of_gen (fun x y => ?_) ⟨⟨D.a⟩⟩ ⟨⟨D.b⟩⟩ ?_ (decomp_twist hA D (zeroForm S))
      · have hmem : (⁅x, y⁆ : CircElem (twist (zeroForm S))).val.val ∈ S.annihilator := by
          rw [twist_circComm_eq hA hcommC (zeroForm S) x.val.val y.val.val]
          simpa [zeroForm] using hcommC x.val.val y.val.val
        exact annCirc_le_center _ (mem_annihilator_twist _ hmem (fun _ => rfl))
      · apply CircElem.ext; apply Twist.ext
        change (⁅(⟨⟨D.a⟩⟩ : CircElem (twist (zeroForm S))), ⟨⟨D.b⟩⟩⁆ :
          CircElem (twist (zeroForm S))).val.val = 1
        rw [twist_circComm_ab hA hcommC D (zeroForm S)]; simpa [zeroForm] using h1
    have hc1 : (⁅(⟨⟨D.a⟩⟩ : CircElem (twist ω)), ⟨⟨D.b⟩⟩⁆ : CircElem (twist ω)).val.val = 1 := by
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (hω.2 hncC ⟨⟨D.a⟩⟩ ⟨⟨D.b⟩⟩)]; rfl
    rw [twist_circComm_ab hA hcommC D ω] at hc1
    have hsq := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hc1)
    have hncT : ¬ ∀ u v : Twist ω, u * v = v * u := fun hc => by
      have h1 := commutatorElement_eq_one_iff_mul_comm.mpr (hc ⟨D.a⟩ ⟨D.b⟩)
      rw [twist_comm_eq hA hcommB ω ⟨D.a⟩ ⟨D.b⟩] at h1
      have h2 := congrArg Twist.val h1
      change ⁅D.a, D.b⁆ * ω.toFun D.a D.b * ω.toFun D.a D.b = 1 at h2
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcommB0 _ _), one_mul, hsq, inv_eq_one] at h2
      exact hkab_ne h2
    exact ⟨⟨fun h => (hncT h).elim, fun h => (h hcommB0).elim⟩,
      ⟨fun _ => hncC, fun _ => hω.2 hncC⟩⟩

private theorem isDual_nonIso {ω : TwistForm S} (hω : ω.IsDual) :
    IsEmpty (CircElem (twist ω) ≃* Twist ω) := ⟨fun e => by
  have ⟨hT, hTC⟩ := isDual_comm_iff hp hB hne hω
  rcases one_comm hp hB hne with ⟨hncB, hcommC⟩ | ⟨hcommB, hncC⟩
  · exact hTC.not.mpr (not_not.mpr hcommC) ((isComm_iff e).mpr (hT.mpr hncB))
  · exact hT.not.mpr (not_not.mpr hcommB) ((isComm_iff e).mp (hTC.mpr hncC))⟩

/-- The two groups change places in the dual. -/
theorem TwistForm.IsDual.exchange {ω : TwistForm S} (hω : ω.IsDual) :
    Nonempty (Twist ω ≃* CircElem S) ∧ Nonempty (CircElem (twist ω) ≃* B) := by
  have : Finite (Twist ω) := finite_twist ω
  have hT : Nat.card (Twist ω) = p ^ 3 := (card_twist ω).trans hB
  have hcommT := (isDual_comm_iff hp hB hne hω).1
  have hexpT : (∀ x : Twist ω, x ^ p = 1) ↔ (∀ x : B, x ^ p = 1) :=
    ⟨fun h x => by have h1 := congrArg Twist.val (h ⟨x⟩); rw [twist_pow_val] at h1; exact h1,
     fun h x => Twist.ext (by rw [twist_pow_val]; exact h x.val)⟩
  have hp2 : 2 < p := by omega
  have hinvB := isType_inv (G := B) hp2; have hinvT := isType_inv (G := Twist ω) hp2
  have hneT := isDual_nonIso hp hB hne hω
  rcases types_of_nonIso hp hB hne with ⟨⟨eC⟩, hBt⟩ | ⟨⟨eC⟩, hBt⟩ | ⟨⟨eC⟩, hBt⟩ | ⟨⟨eC⟩, hBt⟩ <;>
    rcases types_of_nonIso hp hT hneT with ⟨⟨fC⟩, hT'⟩ | ⟨⟨fC⟩, hT'⟩ | ⟨⟨fC⟩, hT'⟩ | ⟨⟨fC⟩, hT'⟩
  all_goals first
    | (obtain ⟨eB⟩ := hBt; obtain ⟨fT⟩ := hT'; exact ⟨⟨fT.trans eC.symm⟩, ⟨fC.trans eB.symm⟩⟩)
    | (have := hinvB.1 hBt; have := hinvT.1 hT'; tauto)
    | (have := hinvB.1 hBt; have := hinvT.2.2.1 hT'; tauto)
    | (have := hinvB.1 hBt; have := hinvT.2.2.2 hT'; tauto)
    | (have := hinvB.2.1 hBt; have := hinvT.2.1 hT'; tauto)
    | (have := hinvB.2.1 hBt; have := hinvT.2.2.1 hT'; tauto)
    | (have := hinvB.2.1 hBt; have := hinvT.2.2.2 hT'; tauto)
    | (have := hinvB.2.2.1 hBt; have := hinvT.1 hT'; tauto)
    | (have := hinvB.2.2.1 hBt; have := hinvT.2.1 hT'; tauto)
    | (have := hinvB.2.2.1 hBt; have := hinvT.2.2.1 hT'; tauto)
    | (have := hinvB.2.2.2 hBt; have := hinvT.1 hT'; tauto)
    | (have := hinvB.2.2.2 hBt; have := hinvT.2.1 hT'; tauto)
    | (have := hinvB.2.2.2 hBt; have := hinvT.2.2.2 hT'; tauto)

/-- The dual of the dual is `S`, by the identity map. -/
theorem TwistForm.IsDual.dual_dual {ω : TwistForm S} (hω : ω.IsDual)
    {ω' : TwistForm (twist ω)} (hω' : ω'.IsDual) :
    ∃ e : BraceIso S (twist ω'), ∀ a, (e.toFun a).val.val = a := by
  have : Finite (Twist ω) := finite_twist ω
  have hT : Nat.card (Twist ω) = p ^ 3 := (card_twist ω).trans hB
  obtain ⟨hA, _, _, _⟩ := ann_structure hp hB hne
  have hannL : ∀ {z}, z ∈ S.annihilator → ∀ w, ω.toFun z w = 1 :=
    fun hz => twistForm_annL hA ω hz
  have hannR : ∀ {z}, z ∈ S.annihilator → ∀ u, ω.toFun u z = 1 :=
    fun hz => twistForm_annR hA ω hz
  let negω : TwistForm (twist ω) :=
    { toFun := fun u v => ⟨(ω.toFun u.val v.val)⁻¹⟩
      mem_annihilator := fun u v =>
        mem_annihilator_twist ω (inv_mem (ω.mem_annihilator u.val v.val))
          (hannL (inv_mem (ω.mem_annihilator u.val v.val)))
      map_mul_left := fun u v w => Twist.ext <| by
        rw [Twist.val_mul, Twist.val_mul, ω.map_mul_left, hannL (ω.mem_annihilator u.val v.val),
          mul_one, ω.map_mul_left, mul_inv_rev,
          ann_mul_comm (inv_mem (ω.mem_annihilator u.val w.val)),
          hannL (inv_mem (ω.mem_annihilator u.val w.val)), mul_one]
      map_mul_right := fun u v w => Twist.ext <| by
        rw [Twist.val_mul, Twist.val_mul, ω.map_mul_right, hannR (ω.mem_annihilator v.val w.val),
          mul_one, ω.map_mul_right, mul_inv_rev,
          ann_mul_comm (inv_mem (ω.mem_annihilator u.val v.val)),
          hannL (inv_mem (ω.mem_annihilator u.val v.val)), mul_one]
      map_self := fun u => Twist.ext (by simp [ω.map_self]; rfl)
      map_map := fun u v w => Twist.ext <| by
        change (ω.toFun (ω.toFun u.val v.val)⁻¹ w.val)⁻¹ = 1
        rw [hannL (inv_mem (ω.mem_annihilator u.val v.val)), inv_one]
      map_lambda := fun a u v => Twist.ext <| by
        change (ω.toFun ((twist ω).lambdaFun a u).val ((twist ω).lambdaFun a v).val)⁻¹ = _
        rw [lambdaFun_twist, lambdaFun_twist, ω.map_lambda] }
  have hmul : ∀ a b : B, (⟨⟨a * b⟩⟩ : Twist negω) = ⟨⟨a⟩⟩ * ⟨⟨b⟩⟩ := fun a b =>
    Twist.ext <| Twist.ext <| by
      rw [Twist.val_mul, Twist.val_mul, Twist.val_mul]
      change a * b = a * b * ω.toFun a b * (ω.toFun a b)⁻¹ *
        ω.toFun (a * b * ω.toFun a b) (ω.toFun a b)⁻¹
      rw [hannR (inv_mem (ω.mem_annihilator a b)), mul_one, mul_inv_cancel_right]
  let e0 : BraceIso S (twist negω) :=
    ⟨⟨fun a => ⟨⟨a⟩⟩, hmul, fun a b => by
        change (⟨⟨S.circ a b⟩⟩ : Twist negω) = ⟨⟨a⟩⟩ * ⟨(twist ω).lambdaFun ⟨a⟩ ⟨b⟩⟩
        rw [show (twist ω).lambdaFun ⟨a⟩ ⟨b⟩ = ⟨S.lambdaFun a b⟩ from
            Twist.ext (lambdaFun_twist _ _ _), ← hmul, circ_eq, lambdaAut_apply]⟩,
      fun x => x.val.val, fun _ => rfl, fun _ => rfl⟩
  have hneg : negω.IsDual := by
    have ⟨hTcomm, hTCcomm⟩ := isDual_comm_iff hp hB hne hω
    let em : B ≃* Twist negω :=
      MulEquiv.mk ⟨e0.toFun, e0.invFun, e0.left_inv, e0.right_inv⟩ e0.map_mul'
    let ec : CircElem S ≃* CircElem (twist negω) :=
      MulEquiv.mk ⟨fun x => ⟨e0.toFun x.val⟩, fun y => ⟨e0.invFun y.val⟩,
        fun _ => rfl, fun _ => rfl⟩ (fun a b => CircElem.ext (e0.map_circ' a.val b.val))
    exact ⟨fun h => (isComm_iff em).mp (not_not.mp (hTcomm.not.mp h)),
      fun h => (isComm_iff ec).mp (not_not.mp (hTCcomm.not.mp h))⟩
  rcases (existsUnique_isDual hp hT (isDual_nonIso hp hB hne hω)).unique hω' hneg with rfl
  exact ⟨e0, fun _ => rfl⟩

omit hne in
private theorem isBraceMap_twist {ω : TwistForm S} (hω : ω.IsDual) {C : Type*} [Group C]
    {T : SkewBrace C} (hneT : IsEmpty (CircElem T ≃* C)) {ω' : TwistForm T} (hω' : ω'.IsDual)
    (f : B ≃ C) (hf : IsBraceMap S T f) :
    IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩) := by
  have : Finite C := Finite.of_equiv B f
  have hC : Nat.card C = p ^ 3 := (Nat.card_congr f).symm.trans hB
  let fm : B ≃* C := MulEquiv.mk f hf.1
  let fc : CircElem S ≃* CircElem T :=
    MulEquiv.mk ⟨fun x => ⟨f x.val⟩, fun y => ⟨f.symm y.val⟩,
      fun x => CircElem.ext (f.symm_apply_apply x.val),
      fun y => CircElem.ext (f.apply_symm_apply y.val)⟩ (fun a b => CircElem.ext (hf.2 a.val b.val))
  have hflam : ∀ a b, f (S.lambdaFun a b) = T.lambdaFun (f a) (f b) := fun a b => by
    change fm (a⁻¹ * S.circ a b) = (fm a)⁻¹ * T.circ (fm a) (fm b)
    rw [map_mul, map_inv]; exact congrArg ((fm a)⁻¹ * ·) (hf.2 a b)
  let ωT : TwistForm T :=
    { toFun := fun x y => f (ω.toFun (f.symm x) (f.symm y))
      mem_annihilator := fun x y => by
        have hz := ω.mem_annihilator (f.symm x) (f.symm y)
        refine ⟨Subgroup.mem_center_iff.mpr fun w => by
            obtain ⟨u, rfl⟩ := f.surjective w
            exact (hf.1 u _).symm.trans ((congrArg f (ann_mul_comm hz u)).trans (hf.1 _ u)),
          MulEquiv.ext fun w => by
            obtain ⟨u, rfl⟩ := f.surjective w
            rw [lambdaAut_apply, ← hflam, ← S.lambdaAut_apply, hz.2.1]; rfl,
          fun w => by
            obtain ⟨u, rfl⟩ := f.surjective w
            rw [lambdaAut_apply, ← hflam, ← S.lambdaAut_apply, hz.2.2]⟩
      map_mul_left := fun x y w => by rw [show f.symm (x * y) = f.symm x * f.symm y from
        fm.symm.map_mul x y, ω.map_mul_left, hf.1]
      map_mul_right := fun x y w => by rw [show f.symm (y * w) = f.symm y * f.symm w from
        fm.symm.map_mul y w, ω.map_mul_right, hf.1]
      map_self := fun x => by rw [ω.map_self]; exact fm.map_one
      map_map := fun x y w => by rw [f.symm_apply_apply, ω.map_map]; exact fm.map_one
      map_lambda := fun a x y => by
        have h1 : ∀ u, f.symm (T.lambdaFun a u) = S.lambdaFun (f.symm a) (f.symm u) := fun u =>
          f.injective (by rw [f.apply_symm_apply, hflam, f.apply_symm_apply, f.apply_symm_apply])
        rw [h1 x, h1 y, ω.map_lambda] }
  have hmulT : ∀ u v : Twist ω, (⟨f (u * v).val⟩ : Twist ωT) = ⟨f u.val⟩ * ⟨f v.val⟩ :=
    fun u v => Twist.ext <| by rw [Twist.val_mul, Twist.val_mul, hf.1, hf.1]; simp [ωT]
  have hcircT : ∀ u v : Twist ω,
      (⟨f ((twist ω).circ u v).val⟩ : Twist ωT) = (twist ωT).circ ⟨f u.val⟩ ⟨f v.val⟩ :=
    fun u v => by
      change (⟨f (u * ⟨S.lambdaFun u.val v.val⟩).val⟩ : Twist ωT) =
        ⟨f u.val⟩ * ⟨T.lambdaFun (f u.val) (f v.val)⟩
      rw [hmulT, hflam]
  have hωT : ωT.IsDual := by
    let emT : Twist ω ≃* Twist ωT := MulEquiv.mk ⟨fun u => ⟨f u.val⟩, fun v => ⟨f.symm v.val⟩,
      fun u => Twist.ext (f.symm_apply_apply u.val), fun v => Twist.ext (f.apply_symm_apply v.val)⟩
      hmulT
    let ecT : CircElem (twist ω) ≃* CircElem (twist ωT) :=
      MulEquiv.mk ⟨fun u => ⟨⟨f u.val.val⟩⟩, fun v => ⟨⟨f.symm v.val.val⟩⟩,
        fun u => CircElem.ext (Twist.ext (f.symm_apply_apply u.val.val)),
        fun v => CircElem.ext (Twist.ext (f.apply_symm_apply v.val.val))⟩
        (fun u v => CircElem.ext (hcircT u.val v.val))
    exact ⟨fun hnc => (isComm_iff emT).mp (hω.1 ((isComm_iff fm).not.mpr hnc)),
      fun hnc => (isComm_iff ecT).mp (hω.2 ((isComm_iff fc).not.mpr hnc))⟩
  rcases (existsUnique_isDual hp hC hneT).unique hω' hωT with rfl
  exact ⟨hmulT, hcircT⟩

/-- A bijection is an isomorphism of skew braces iff it is one of the duals (`Aut(B̂) = Aut(B)`). -/
theorem TwistForm.IsDual.isBraceMap_iff {ω : TwistForm S} (hω : ω.IsDual) {C : Type*} [Group C]
    {T : SkewBrace C} (hneT : IsEmpty (CircElem T ≃* C)) {ω' : TwistForm T} (hω' : ω'.IsDual)
    (f : B ≃ C) :
    IsBraceMap S T f ↔ IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩) := by
  refine ⟨isBraceMap_twist hp hB hω hneT hω' f, fun hg => ?_⟩
  have : Finite C := Finite.of_equiv B f
  have hC : Nat.card C = p ^ 3 := (Nat.card_congr f).symm.trans hB
  have : Finite (Twist ω) := finite_twist ω; have : Finite (Twist ω') := finite_twist ω'
  have hTw : Nat.card (Twist ω) = p ^ 3 := (card_twist ω).trans hB
  have hTw' : Nat.card (Twist ω') = p ^ 3 := (card_twist ω').trans hC
  obtain ⟨ω2, hω2, -⟩ := existsUnique_isDual hp hTw (isDual_nonIso hp hB hne hω)
  obtain ⟨ω2', hω2', -⟩ := existsUnique_isDual hp hTw' (isDual_nonIso hp hC hneT hω')
  let g : Twist ω ≃ Twist ω' := ⟨fun u => ⟨f u.val⟩, fun v => ⟨f.symm v.val⟩,
    fun u => Twist.ext (f.symm_apply_apply u.val), fun v => Twist.ext (f.apply_symm_apply v.val)⟩
  have hg2 := isBraceMap_twist hp hTw hω2 (isDual_nonIso hp hC hneT hω') hω2' g hg
  obtain ⟨eS, heS⟩ := hω.dual_dual hp hB hne hω2
  obtain ⟨eT, heT⟩ := hω'.dual_dual hp hC hneT hω2'
  have heS' : ∀ a, eS.toFun a = ⟨⟨a⟩⟩ := fun a => Twist.ext (Twist.ext (heS a))
  have heT' : ∀ c, eT.toFun c = ⟨⟨c⟩⟩ := fun c => Twist.ext (Twist.ext (heT c))
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h1 := hg2.1 (eS.toFun a) (eS.toFun b); rw [← eS.map_mul', heS', heS', heS'] at h1
    have h2 := eT.map_mul' (f a) (f b); rw [heT', heT', heT'] at h2
    exact congrArg (fun x => x.val.val) (h1.trans h2.symm)
  · have h1 := hg2.2 (eS.toFun a) (eS.toFun b); rw [← eS.map_circ', heS', heS', heS'] at h1
    have h2 := eT.map_circ' (f a) (f b); rw [heT', heT', heT'] at h2
    exact congrArg (fun x => x.val.val) (h1.trans h2.symm)

end
end SkewBrace

/-! ### Theorem B: duality on isomorphism classes -/

private def twistBraceIso {B C : Type*} [Group B] [Group C] {S : SkewBrace B} {T : SkewBrace C}
    {ω : SkewBrace.TwistForm S} {ω' : SkewBrace.TwistForm T} (f : B ≃ C)
    (hf : SkewBrace.IsBraceMap (SkewBrace.twist ω) (SkewBrace.twist ω') (fun u => ⟨f u.val⟩)) :
    BraceIso (SkewBrace.twist ω) (SkewBrace.twist ω') :=
  ⟨⟨fun u => ⟨f u.val⟩, hf.1, hf.2⟩, fun v => ⟨f.symm v.val⟩,
   fun u => SkewBrace.Twist.ext (f.symm_apply_apply u.val),
   fun v => SkewBrace.Twist.ext (f.apply_symm_apply v.val)⟩

private theorem dualClassMap_spec {p : ℕ} [Fact p.Prime] (hp : 3 < p) (G N : Type*) [Group G]
    [Finite G] [Group N] [Finite N] (hN : Nat.card N = p ^ 3) (hne : IsEmpty (G ≃* N)) :
    ∃ Φ : BraceIsoClasses G N → BraceIsoClasses N G, ∀ S T,
      Φ (Quotient.mk _ S) = Quotient.mk _ T ↔
        ∃ ω : SkewBrace.TwistForm S.val, ω.IsDual ∧
          Nonempty (BraceIso (SkewBrace.twist ω) T.val) := by
  have hne_of : ∀ S : GSkewBrace G N, IsEmpty (CircElem S.val ≃* N) := fun S =>
    ⟨fun e => hne.false ((Classical.choice S.property).symm.trans e)⟩
  have hstep : ∀ S : GSkewBrace G N, ∃ T : GSkewBrace N G,
      ∃ ω : SkewBrace.TwistForm S.val, ω.IsDual ∧
        Nonempty (BraceIso (SkewBrace.twist ω) T.val) := fun S => by
    obtain ⟨ω, hω, -⟩ := SkewBrace.existsUnique_isDual hp hN (hne_of S)
    obtain ⟨⟨eA⟩, ⟨eC⟩⟩ := hω.exchange hp hN (hne_of S)
    let eG : SkewBrace.Twist ω ≃* G := eA.trans (Classical.choice S.property)
    let T := (SkewBrace.twist ω).transport eG
    have hTC : Nonempty (CircElem T ≃* N) :=
      ⟨(MulEquiv.mk ⟨fun x => ⟨eG.symm x.val⟩, fun y => ⟨eG y.val⟩,
          fun x => CircElem.ext (eG.apply_symm_apply x.val),
          fun y => CircElem.ext (eG.symm_apply_apply y.val)⟩
        fun x y => CircElem.ext <| by
          change eG.symm (T.circ x.val y.val) = (SkewBrace.twist ω).circ _ _
          simp [T, SkewBrace.transport]).trans eC⟩
    exact ⟨⟨T, hTC⟩, ω, hω, ⟨⟨⟨eG, eG.map_mul, fun _ _ => by simp [T, SkewBrace.transport]⟩,
      eG.symm, eG.left_inv, eG.right_inv⟩⟩⟩
  let raw (S : GSkewBrace G N) := Classical.choose (hstep S)
  have hraw (S : GSkewBrace G N) := Classical.choose_spec (hstep S)
  refine ⟨Quotient.lift (fun S => Quotient.mk _ (raw S)) fun S1 S2 ⟨e⟩ => Quotient.sound ?_,
    fun S T => ?_⟩
  · obtain ⟨ω1, hω1, ⟨i1⟩⟩ := hraw S1; obtain ⟨ω2, hω2, ⟨i2⟩⟩ := hraw S2
    let f : N ≃ N := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩
    have hf := (hω1.isBraceMap_iff hp hN (hne_of S1) (hne_of S2) hω2 f).mp ⟨e.map_mul', e.map_circ'⟩
    exact ⟨i1.symm.trans ((twistBraceIso f hf).trans i2)⟩
  · change Quotient.mk (braceIsoSetoid N G) (raw S) = Quotient.mk (braceIsoSetoid N G) T ↔ _
    rw [Quotient.eq]; obtain ⟨ω0, hω0, ⟨i0⟩⟩ := hraw S
    refine ⟨fun ⟨e⟩ => ⟨ω0, hω0, ⟨i0.trans e⟩⟩, fun ⟨ω, hω, ⟨e⟩⟩ => ?_⟩
    rcases (SkewBrace.existsUnique_isDual hp hN (hne_of S)).unique hω hω0 with rfl
    exact ⟨i0.symm.trans e⟩

private theorem dualClassMap_invol {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (hA : Nat.card A = p ^ 3) (hB : Nat.card B = p ^ 3) (hAB : IsEmpty (A ≃* B))
    (F1 : BraceIsoClasses A B → BraceIsoClasses B A)
    (F2 : BraceIsoClasses B A → BraceIsoClasses A B)
    (h1 : ∀ S T, F1 (Quotient.mk _ S) = Quotient.mk _ T ↔
      ∃ ω : SkewBrace.TwistForm S.val, ω.IsDual ∧ Nonempty (BraceIso (SkewBrace.twist ω) T.val))
    (h2 : ∀ T S, F2 (Quotient.mk _ T) = Quotient.mk _ S ↔
      ∃ ω : SkewBrace.TwistForm T.val, ω.IsDual ∧ Nonempty (BraceIso (SkewBrace.twist ω) S.val)) :
    ∀ x, F2 (F1 x) = x := fun x =>
  Quotient.inductionOn x fun S => by
    obtain ⟨T, hT⟩ := Quotient.exists_rep (F1 (Quotient.mk _ S))
    rw [← hT, h2]; obtain ⟨ω, hω, ⟨e⟩⟩ := (h1 S T).mp hT.symm
    have hneS : IsEmpty (CircElem S.val ≃* B) :=
      ⟨fun i => hAB.false ((Classical.choice S.property).symm.trans i)⟩
    have hneT : IsEmpty (CircElem T.val ≃* A) :=
      ⟨fun i => hAB.false (i.symm.trans (Classical.choice T.property))⟩
    have : Finite (SkewBrace.Twist ω) := SkewBrace.finite_twist ω
    have hTw : Nat.card (SkewBrace.Twist ω) = p ^ 3 := (SkewBrace.card_twist ω).trans hB
    have hneTw := SkewBrace.isDual_nonIso hp hB hneS hω
    obtain ⟨ω2, hω2, -⟩ := SkewBrace.existsUnique_isDual hp hTw hneTw
    obtain ⟨ωT, hωT, -⟩ := SkewBrace.existsUnique_isDual hp hA hneT
    obtain ⟨eDD, -⟩ := hω.dual_dual hp hB hneS hω2
    let f : SkewBrace.Twist ω ≃ A := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩
    have hf := (hω2.isBraceMap_iff hp hTw hneTw hneT hωT f).mp ⟨e.map_mul', e.map_circ'⟩
    exact ⟨ωT, hωT, ⟨(eDD.trans (twistBraceIso f hf)).symm⟩⟩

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
  obtain ⟨Φ1, hΦ1⟩ := dualClassMap_spec hp G N hN hne
  obtain ⟨Φ2, hΦ2⟩ := dualClassMap_spec hp N G hG hne'
  exact ⟨⟨Φ1, Φ2, dualClassMap_invol hp hG hN hne Φ1 Φ2 hΦ1 hΦ2,
    dualClassMap_invol hp hN hG hne' Φ2 Φ1 hΦ2 hΦ1⟩, hΦ1⟩

end SkewBraces
