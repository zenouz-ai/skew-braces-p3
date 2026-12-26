import SkewBraces.Duality

/-!
# Dual forms of skew braces of odd prime power order

A form `ω` is *dual* for a skew brace `B` if every operation of `B` that is not commutative becomes commutative in
`B^ω = (B, ⊕, ⊙)`. Let `B` be a finite skew brace of odd prime power order.

* There is at most one form for which `⊙` is commutative, and at most one for which `⊕` is
  (`eq_of_circ_comm`, `eq_of_mul_comm`).
* Hence, if exactly one operation of `B` is commutative and `ω` is dual, exactly the other one is commutative in `B^ω`
  (`IsDual.oneComm`), the dual of `B^ω` is `B` (`IsDual.exists_braceIso`), and a bijection is an isomorphism of
  skew braces if and only if it is one of the duals (`IsDual.isBraceMap_twist_iff`).

These statements use neither the order `p³` nor coordinates. Theorem B and the results at order `pⁿ` are applications.
-/

open scoped commutatorElement IsMulCommutative

noncomputable section
namespace SkewBraces.SkewBrace

variable {p : ℕ} [Fact p.Prime] {B C : Type*} [Group B] [Group C] {S : SkewBrace B} {T : SkewBrace C}

theorem card_circElem (S : SkewBrace B) : Nat.card (CircElem S) = Nat.card B :=
  Nat.card_congr ⟨CircElem.val, CircElem.mk, fun _ => rfl, fun _ => rfl⟩

theorem card_twistElem (ω : TwistForm S) : Nat.card (Twist ω) = Nat.card B :=
  Nat.card_congr ⟨Twist.val, Twist.mk, fun _ => rfl, fun _ => rfl⟩

instance [Finite B] : Finite (CircElem S) := Finite.of_injective CircElem.val fun _ _ => CircElem.ext

instance [Finite B] (ω : TwistForm S) : Finite (Twist ω) :=
  Finite.of_injective Twist.val fun _ _ => Twist.ext

theorem isPGroup_of_card_eq {G H : Type*} [Group G] [Group H] [Finite G] (hG : IsPGroup p G)
    (h : Nat.card H = Nat.card G) : IsPGroup p H := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  exact IsPGroup.of_card (h.trans hn)

/-! ### Fixed points of the maps `λ_a` -/

/-- If the `p`-group `B` has a proper normal subgroup `R` that is invariant under all `λ_a`, then all `λ_a` fix some
class `c ≠ 1` modulo `R`. -/
theorem exists_fixed_class [Finite B] (hB : IsPGroup p B) (R : Subgroup B) [R.Normal] (hR : R ≠ ⊤)
    (hinv : ∀ x, ∀ b ∈ R, S.lambdaFun x b ∈ R) : ∃ c ∉ R, ∀ x, c⁻¹ * S.lambdaFun x c ∈ R := by
  have : Nontrivial (B ⧸ R) := QuotientGroup.nontrivial_iff.mpr hR
  have hdvd : p ∣ Nat.card (B ⧸ R) := by
    obtain ⟨n, hn, h⟩ := (hB.to_quotient R).nontrivial_iff_card.mp inferInstance
    exact h ▸ dvd_pow_self p hn.ne'
  let q (x : B) : B ⧸ R →* B ⧸ R := QuotientGroup.map R R (S.lambdaAut x).toMonoidHom (hinv x)
  let : MulAction (CircElem S) (B ⧸ R) :=
    { smul := fun x => q x.val
      one_smul := by
        rintro ⟨b⟩
        exact congrArg (QuotientGroup.mk (s := R)) (DFunLike.congr_fun S.lambdaAut_circOne b)
      mul_smul := by
        rintro x y ⟨b⟩
        exact congrArg (QuotientGroup.mk (s := R)) (S.lambdaFun_comp x.val y.val b).symm }
  obtain ⟨c, hc, hc1⟩ := (isPGroup_of_card_eq hB (card_circElem S)).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (B ⧸ R) hdvd (a := 1) fun x => map_one (q x.val)
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨c, fun h => hc1 ((QuotientGroup.eq_one_iff c).mpr h).symm,
    fun x => QuotientGroup.eq.mp (hc ⟨x⟩).symm⟩

/-- An invariant subgroup of order `p` of a `p`-group is fixed by all `λ_a`. -/
theorem lambdaFun_eq_self_of_card [Finite B] (hB : IsPGroup p B) (T : Subgroup B) (hT : Nat.card T = p)
    (hinv : ∀ x, ∀ b ∈ T, S.lambdaFun x b ∈ T) {t : B} (ht : t ∈ T) (x : B) : S.lambdaFun x t = t := by
  let : MulAction (CircElem S) T :=
    { smul := fun x t => ⟨S.lambdaFun x.val t, hinv x.val t t.2⟩
      one_smul := fun t => Subtype.ext (DFunLike.congr_fun S.lambdaAut_circOne t.val)
      mul_smul := fun x y t => Subtype.ext (S.lambdaFun_comp x.val y.val t.val).symm }
  obtain ⟨s, hs, hs1⟩ := (isPGroup_of_card_eq hB (card_circElem S)).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    T (dvd_of_eq hT.symm) (a := 1) fun x => Subtype.ext (S.lambdaFun_one x.val)
  obtain ⟨n, hn⟩ := mem_zpowers_of_prime_card hT (g' := ⟨t, ht⟩) hs1.symm
  rw [← show (s : B) ^ n = t from congrArg Subtype.val hn, ← S.lambdaAut_apply, map_zpow, S.lambdaAut_apply,
    show S.lambdaFun x s = s from congrArg Subtype.val (hs ⟨x⟩)]

/-- An element that is central for both operations and fixed by all `λ_a` is in the annihilator. -/
theorem mem_annihilator_of_central {z : B} (hz : z ∈ Subgroup.center B) (hfix : ∀ a, S.lambdaFun a z = z)
    (hcirc : ∀ a, S.circ z a = S.circ a z) : z ∈ S.annihilator := by
  refine ⟨hz, MulEquiv.ext fun a => ?_, hfix⟩
  have h := hcirc a
  rw [circ_eq, circ_eq, S.lambdaAut_apply a, hfix, Subgroup.mem_center_iff.mp hz a] at h
  exact mul_left_cancel h

/-! ### Uniqueness -/

/-- **Uniqueness (8.4).** Let `δ` be an alternating biadditive form on a finite `p`-group `(B, ⊕)`, `p` odd, that is
`λ`-invariant and does not see the difference of `a ⊙ b` and `b ⊙ a`. If `δ(a, λ_a b) = δ(b, λ_b a)` for all
`a, b`, then `δ` is trivial. Proof: otherwise the `p`-group `(B, ⊙)` fixes a class `c ≠ 1` modulo the
radical, and then `δ(a, c) = δ(c, a) = δ(a, c)⁻¹` for all `a`. -/
theorem form_eq_one [Finite B] (hB : IsPGroup p B) {Z : Type*} [CommGroup Z]
    (hZ : ∀ z : Z, z * z = 1 → z = 1) (δ : B → B → Z)
    (hleft : ∀ a b c, δ (a * b) c = δ a c * δ b c) (hright : ∀ a b c, δ a (b * c) = δ a b * δ a c)
    (hself : ∀ a, δ a a = 1)
    (hinv : ∀ x a b, δ (S.lambdaFun x a) (S.lambdaFun x b) = δ a b)
    (hcomm : ∀ x a b, δ x (S.circ a b) = δ x (S.circ b a))
    (hsymm : ∀ a b, δ a (S.lambdaFun a b) = δ b (S.lambdaFun b a)) (a b : B) : δ a b = 1 := by
  let R : Subgroup B := ⨅ a, (MonoidHom.mk' (δ a) (hright a)).ker
  have hR : ∀ {b}, b ∈ R ↔ ∀ a, δ a b = 1 := fun {b} => Subgroup.mem_iInf
  have : R.Normal := Subgroup.normal_iInf_normal fun a => MonoidHom.normal_ker _
  by_contra hne
  obtain ⟨c, hc, hfixc⟩ := exists_fixed_class (S := S) hB R
    (fun h => hne (hR.mp (h ▸ Subgroup.mem_top b) a)) fun x b hb => hR.mpr fun a => by
      obtain ⟨a', rfl⟩ := S.lambdaFun_surjective x a
      exact (hinv x a' b).trans (hR.mp hb a')
  refine hc (hR.mpr fun a => ?_)
  -- `λ_a c` and `c` agree modulo the radical.
  have hfix : ∀ x a, δ x (S.lambdaFun a c) = δ x c := fun x a => by
    have h2 := hright x c (c⁻¹ * S.lambdaFun a c)
    rwa [mul_inv_cancel_left, hR.mp (hfixc a) x, mul_one] at h2
  have h1 : δ a c = δ c a := by
    have h := hcomm c a c
    rw [circ_eq, circ_eq, hright, hright, hself, one_mul, S.lambdaAut_apply, S.lambdaAut_apply,
      hfix, hself, mul_one, ← hsymm, hfix] at h
    exact h.symm
  have h2 := hself (a * c)
  rw [hleft, hright, hright, hself, hself, one_mul, mul_one, ← h1] at h2
  exact hZ _ h2

@[ext] theorem TwistForm.ext {ω₁ ω₂ : TwistForm S} (h : ∀ u v, ω₁.toFun u v = ω₂.toFun u v) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr; funext u v; exact h u v

/-- The second operation of `B^ω`, in terms of `B`. -/
theorem val_circ_twist (ω : TwistForm S) (u v : Twist ω) :
    ((twist ω).circ u v).val = S.circ u.val v.val * ω.toFun u.val (S.lambdaFun u.val v.val) := by
  change u.val * S.lambdaFun u.val v.val * _ = _
  rw [circ_eq, lambdaAut_apply]

/-- At most one form makes the first operation commutative. -/
theorem TwistForm.eq_of_mul_comm (hodd : Odd (Nat.card B)) {ω₁ ω₂ : TwistForm S}
    (h₁ : ∀ u v : Twist ω₁, u * v = v * u) (h₂ : ∀ u v : Twist ω₂, u * v = v * u) : ω₁ = ω₂ := by
  have key : ∀ ω : TwistForm S, (∀ u v : Twist ω, u * v = v * u) → ∀ u v,
      ω.toFun u v * ω.toFun u v = (u * v)⁻¹ * (v * u) := fun ω h u v => by
    have h1 : u * v * ω.toFun u v = v * u * ω.toFun v u := congrArg Twist.val (h ⟨u⟩ ⟨v⟩)
    rw [ω.antisymm v u, eq_mul_inv_iff_mul_eq, mul_assoc] at h1
    exact eq_inv_mul_of_mul_eq h1
  exact TwistForm.ext fun u v => eq_of_sq_eq hodd ((key ω₁ h₁ u v).trans (key ω₂ h₂ u v).symm)

/-- At most one form makes the second operation commutative. -/
theorem TwistForm.eq_of_circ_comm [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B)) {ω₁ ω₂ : TwistForm S}
    (h₁ : ∀ u v, (twist ω₁).circ u v = (twist ω₁).circ v u)
    (h₂ : ∀ u v, (twist ω₂).circ u v = (twist ω₂).circ v u) : ω₁ = ω₂ := by
  have key : ∀ ω : TwistForm S, (∀ u v, (twist ω).circ u v = (twist ω).circ v u) → ∀ a b,
      S.circ a b * ω.toFun a (S.lambdaFun a b) = S.circ b a * ω.toFun b (S.lambdaFun b a) := fun ω h a b => by
    have h1 := congrArg Twist.val (h ⟨a⟩ ⟨b⟩)
    rwa [val_circ_twist, val_circ_twist] at h1
  -- The values of a form, in the centre of `(B, ⊕)`.
  let F (ω : TwistForm S) (a b : B) : Subgroup.center B := ⟨ω.toFun a b, (ω.mem_annihilator a b).1⟩
  have hFl : ∀ ω a b c, F ω (a * b) c = F ω a c * F ω b c := fun ω a b c => Subtype.ext (ω.map_mul_left a b c)
  have hFr : ∀ ω a b c, F ω a (b * c) = F ω a b * F ω a c := fun ω a b c => Subtype.ext (ω.map_mul_right a b c)
  have hFs : ∀ ω a, F ω a a = 1 := fun ω a => Subtype.ext (ω.map_self a)
  have hFz : ∀ ω x a b, F ω x (ω.toFun a b) = 1 := fun ω x a b => Subtype.ext <| by
    change ω.toFun x (ω.toFun a b) = 1
    rw [ω.antisymm, ω.map_map, inv_one]
  have hFc : ∀ ω, (∀ u v, (twist ω).circ u v = (twist ω).circ v u) → ∀ x a b,
      F ω x (S.circ a b) = F ω x (S.circ b a) := fun ω h x a b => by
    have h1 := congrArg (F ω x) (key ω h a b)
    rwa [hFr, hFr, hFz, hFz, mul_one, mul_one] at h1
  have hquot : ∀ ω, (∀ u v, (twist ω).circ u v = (twist ω).circ v u) → ∀ a b,
      ((F ω b (S.lambdaFun b a) * (F ω a (S.lambdaFun a b))⁻¹ : Subgroup.center B) : B) =
        (S.circ b a)⁻¹ * S.circ a b := fun ω h a b => by
    change ω.toFun b _ * (ω.toFun a _)⁻¹ = _
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← key ω h a b, mul_inv_cancel_right]
  have h := form_eq_one (S := S) hB (Z := Subgroup.center B)
    (fun z hz => Subtype.ext (eq_of_sq_eq hodd ((congrArg Subtype.val hz).trans (mul_one 1).symm)))
    (fun a b => F ω₁ a b * (F ω₂ a b)⁻¹)
    (fun a b c => by simp only [hFl, mul_inv]; exact mul_mul_mul_comm ..)
    (fun a b c => by simp only [hFr, mul_inv]; exact mul_mul_mul_comm ..)
    (fun a => by simp only [hFs, inv_one, mul_one])
    (fun x a b => by simp only [F, ω₁.map_lambda, ω₂.map_lambda])
    (fun x a b => by simp only [hFc ω₁ h₁ x a b, hFc ω₂ h₂ x a b])
    (fun a b => by
      have h : F ω₁ b (S.lambdaFun b a) * (F ω₁ a (S.lambdaFun a b))⁻¹ =
          F ω₂ b (S.lambdaFun b a) * (F ω₂ a (S.lambdaFun a b))⁻¹ :=
        Subtype.ext ((hquot ω₁ h₁ a b).trans (hquot ω₂ h₂ a b).symm)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_div_eq_div] at h
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, h])
  exact TwistForm.ext fun u v => congrArg Subtype.val (mul_inv_eq_one.mp (h u v))

/-! ### Dual forms -/

/-- The form `ω` of Proposition 8.3: each non-commutative operation of `S` becomes commutative. -/
def TwistForm.IsDual (ω : TwistForm S) : Prop :=
  ((¬ ∀ a b : B, a * b = b * a) → ∀ u v : Twist ω, u * v = v * u) ∧
    ((¬ ∀ a b : CircElem S, a * b = b * a) → ∀ u v : CircElem (twist ω), u * v = v * u)

/-- Exactly one of the two operations is commutative. -/
def OneComm (S : SkewBrace B) : Prop := (∀ a b : B, a * b = b * a) ↔ ¬ ∀ a b : CircElem S, a * b = b * a

theorem circ_comm_iff : (∀ a b : CircElem S, a * b = b * a) ↔ ∀ a b, S.circ a b = S.circ b a :=
  ⟨fun h a b => congrArg CircElem.val (h ⟨a⟩ ⟨b⟩), fun h a b => CircElem.ext (h a.val b.val)⟩

/-- The trivial form. -/
instance : One (TwistForm S) :=
  ⟨⟨fun _ _ => 1, fun _ _ => one_mem _, fun _ _ _ => by simp, fun _ _ _ => by simp,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

theorem twist_one_mul_comm_iff : (∀ u v : Twist (1 : TwistForm S), u * v = v * u) ↔ ∀ a b : B, a * b = b * a := by
  have h : ∀ u v : Twist (1 : TwistForm S), (u * v).val = u.val * v.val := fun u v => mul_one _
  exact ⟨fun hc a b => by simpa only [h] using congrArg Twist.val (hc ⟨a⟩ ⟨b⟩),
    fun hc u v => Twist.ext (by rw [h, h, hc])⟩

theorem twist_one_circ_comm_iff : (∀ u v : CircElem (twist (1 : TwistForm S)), u * v = v * u) ↔
    ∀ a b : CircElem S, a * b = b * a := by
  have h : ∀ u v, ((twist (1 : TwistForm S)).circ u v).val = S.circ u.val v.val := fun u v =>
    (val_circ_twist _ u v).trans (mul_one _)
  rw [circ_comm_iff, circ_comm_iff]
  exact ⟨fun hc a b => by simpa only [h] using congrArg Twist.val (hc ⟨a⟩ ⟨b⟩),
    fun hc u v => Twist.ext (by rw [h, h, hc])⟩

section Dual
variable [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B)) (hS : S.OneComm)
include hB hodd hS

/-- There is at most one dual form. -/
theorem TwistForm.IsDual.unique {ω₁ ω₂ : TwistForm S} (h₁ : ω₁.IsDual) (h₂ : ω₂.IsDual) : ω₁ = ω₂ := by
  by_cases hc : ∀ a b : B, a * b = b * a
  · exact TwistForm.eq_of_circ_comm hB hodd (circ_comm_iff.mp (h₁.2 (hS.mp hc))) (circ_comm_iff.mp (h₂.2 (hS.mp hc)))
  · exact TwistForm.eq_of_mul_comm hodd (h₁.1 hc) (h₂.1 hc)

/-- The two operations of the dual exchange their roles: otherwise the dual form would be trivial. -/
theorem TwistForm.IsDual.comm_iff {ω : TwistForm S} (hω : ω.IsDual) :
    ((∀ u v : Twist ω, u * v = v * u) ↔ ¬ ∀ a b : B, a * b = b * a) ∧
      ((∀ u v : CircElem (twist ω), u * v = v * u) ↔ ¬ ∀ a b : CircElem S, a * b = b * a) := by
  refine ⟨⟨fun h hc => ?_, hω.1⟩, ⟨fun h hc => ?_, hω.2⟩⟩
  · obtain rfl : ω = 1 := TwistForm.eq_of_mul_comm hodd h (twist_one_mul_comm_iff.mpr hc)
    exact hS.mp hc (twist_one_circ_comm_iff.mp (hω.2 (hS.mp hc)))
  · obtain rfl : ω = 1 :=
      TwistForm.eq_of_circ_comm hB hodd (circ_comm_iff.mp h) (circ_comm_iff.mp (twist_one_circ_comm_iff.mpr hc))
    have hnc : ¬ ∀ a b : B, a * b = b * a := fun h1 => hS.mp h1 hc
    exact hnc (twist_one_mul_comm_iff.mp (hω.1 hnc))

theorem TwistForm.IsDual.oneComm {ω : TwistForm S} (hω : ω.IsDual) : (twist ω).OneComm := by
  have h := hω.comm_iff hB hodd hS
  unfold OneComm at hS ⊢
  rw [h.1, h.2, hS]

end Dual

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

/-! ### Subgroups of the annihilator -/

/-- A subgroup of the annihilator is also a subgroup for the second operation. -/
def circSubgroup (T : Subgroup B) (hT : T ≤ S.annihilator) : Subgroup (CircElem S) where
  carrier := {x | x.val ∈ T}
  one_mem' := by change S.circOne ∈ T; rw [S.circOne_eq_one]; exact T.one_mem
  mul_mem' {x y} hx hy := by
    change S.circ x.val y.val ∈ T
    rw [circ_eq, (hT hx).2.1]
    exact mul_mem hx hy
  inv_mem' {x} hx := by
    change S.circInv x.val ∈ T
    have h : S.circInv x.val = x.val⁻¹ := S.circ_left_injective x.val <| by
      rw [S.circ_inv_right, S.circOne_eq_one, circ_eq, (hT hx).2.1, MulAut.one_apply, mul_inv_cancel]
    exact h ▸ inv_mem hx

theorem card_circSubgroup {T : Subgroup B} (hT : T ≤ S.annihilator) : Nat.card (circSubgroup T hT) = Nat.card T :=
  Nat.card_congr ⟨fun x => ⟨x.val.val, x.2⟩, fun z => ⟨⟨z.val⟩, z.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem circSubgroup_le_center {T : Subgroup B} (hT : T ≤ S.annihilator) :
    circSubgroup T hT ≤ Subgroup.center (CircElem S) := fun z hz =>
  Subgroup.mem_center_iff.mpr fun a => CircElem.ext <| by
    change S.circ a.val z.val = S.circ z.val a.val
    rw [circ_eq, circ_eq, (hT hz).2.1, (hT hz).2.2, ann_mul_comm (hT hz)]; rfl

/-- A subgroup of the annihilator on which `ω` is trivial is also a subgroup for the new sum. -/
def twistSubgroup (ω : TwistForm S) (T : Subgroup B) (h0 : ∀ z ∈ T, ∀ b, ω.toFun z b = 1) : Subgroup (Twist ω) where
  carrier := {x | x.val ∈ T}
  one_mem' := T.one_mem
  mul_mem' {x y} hx hy := by
    change x.val * y.val * ω.toFun x.val y.val ∈ T
    rw [h0 _ hx, mul_one]
    exact mul_mem hx hy
  inv_mem' {_} hx := T.inv_mem hx

theorem card_twistSubgroup {ω : TwistForm S} {T : Subgroup B} (h0 : ∀ z ∈ T, ∀ b, ω.toFun z b = 1) :
    Nat.card (twistSubgroup ω T h0) = Nat.card T :=
  Nat.card_congr ⟨fun x => ⟨x.val.val, x.2⟩, fun z => ⟨⟨z.val⟩, z.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem circComm_eq_one (h : ∀ a b : CircElem S, a * b = b * a) (a b : B) : S.circComm a b = 1 :=
  (congrArg CircElem.val (commutatorElement_eq_one_iff_mul_comm.mpr (h ⟨a⟩ ⟨b⟩))).trans S.circOne_eq_one

theorem circ_eq_circComm_mul {a b : B} (h : S.circComm a b ∈ S.annihilator) :
    S.circ a b = S.circComm a b * S.circ b a := by
  have h1 : ∀ x y : CircElem S, x * y = ⁅x, y⁆ * (y * x) := fun x y => by
    simp [commutatorElement_def, mul_assoc]
  exact (congrArg CircElem.val (h1 ⟨a⟩ ⟨b⟩)).trans <| by
    change S.circ (S.circComm a b) (S.circ b a) = _
    rw [circ_eq, h.2.1, MulAut.one_apply]

/-- If `T ≤ Ann(B)` contains the commutators of `⊙` and the values of `ω`, it contains the commutators of the new
second operation. -/
theorem circComm_twist_mem {ω : TwistForm S} {T : Subgroup B} (hT : T ≤ S.annihilator)
    (h0 : ∀ z ∈ T, ∀ b, ω.toFun z b = 1) (hcomm : ∀ a b, S.circComm a b ∈ T) (hω : ∀ a b, ω.toFun a b ∈ T)
    (a b : Twist ω) : (twist ω).circComm a b ∈ twistSubgroup ω T h0 := by
  let z := S.circComm a.val b.val * (ω.toFun a.val (S.lambdaFun a.val b.val) *
    (ω.toFun b.val (S.lambdaFun b.val a.val))⁻¹)
  have hz : z ∈ T := mul_mem (hcomm _ _) (mul_mem (hω _ _) (inv_mem (hω _ _)))
  let x : CircElem (twist ω) := ⟨a⟩
  let y : CircElem (twist ω) := ⟨b⟩
  have h : x * y = ⟨⟨z⟩⟩ * (y * x) := CircElem.ext <| Twist.ext <| by
    change ((twist ω).circ a b).val = ((twist ω).circ ⟨z⟩ ((twist ω).circ b a)).val
    rw [val_circ_twist, val_circ_twist, h0 z hz, mul_one, circ_eq (S := S) z, (hT hz).2.1, MulAut.one_apply,
      val_circ_twist, circ_eq_circComm_mul (hT (hcomm _ _)),
      mul_ann_mul (hT (mul_mem (hω _ _) (inv_mem (hω _ _)))), inv_mul_cancel_right, mul_assoc]
  have h1 : ⁅x, y⁆ = ⟨⟨z⟩⟩ := by
    rw [commutatorElement_def, h]; group
  change ⁅x, y⁆.val.val ∈ T
  rw [h1]; exact hz

/-! ### The form `-ω` changes `B^ω` back to `B` -/

theorem TwistForm.inv_val_left (ω : TwistForm S) (u v w : B) : ω.toFun (ω.toFun u v)⁻¹ w = 1 :=
  (map_inv (MonoidHom.mk' (ω.toFun · w) (ω.map_mul_left · · w)) _).trans (inv_eq_one.mpr (ω.map_map u v w))

theorem TwistForm.inv_val_right (ω : TwistForm S) (u v w : B) : ω.toFun w (ω.toFun u v)⁻¹ = 1 := by
  rw [ω.antisymm, ω.inv_val_left, inv_one]

/-- The form `-ω` on `B^ω`. -/
def TwistForm.neg (ω : TwistForm S) : TwistForm (twist ω) where
  toFun u v := ⟨(ω.toFun u.val v.val)⁻¹⟩
  mem_annihilator u v :=
    mem_annihilator_twist ω (inv_mem (ω.mem_annihilator u.val v.val)) (ω.inv_val_left _ _)
  map_mul_left u v w := Twist.ext <| by
    rw [Twist.val_mul, Twist.val_mul, ω.map_mul_left, ω.map_map, mul_one, ω.map_mul_left, mul_inv_rev,
      ann_mul_comm (inv_mem (ω.mem_annihilator u.val w.val)), ω.inv_val_left, mul_one]
  map_mul_right u v w := Twist.ext <| by
    rw [Twist.val_mul, Twist.val_mul, ω.map_mul_right, ω.antisymm u.val (ω.toFun _ _), ω.map_map, inv_one,
      mul_one, ω.map_mul_right, mul_inv_rev, ann_mul_comm (inv_mem (ω.mem_annihilator u.val v.val)),
      ω.inv_val_left, mul_one]
  map_self u := Twist.ext (by simp [ω.map_self]; rfl)
  map_map u v w := Twist.ext <| by
    change (ω.toFun (ω.toFun u.val v.val)⁻¹ w.val)⁻¹ = 1
    rw [ω.inv_val_left, inv_one]
  map_lambda a u v := Twist.ext <| by
    change (ω.toFun ((twist ω).lambdaFun a u).val ((twist ω).lambdaFun a v).val)⁻¹ = _
    rw [lambdaFun_twist, lambdaFun_twist, ω.map_lambda]

/-- The identity map is an isomorphism from `B` to `(B^ω)^(-ω)`. -/
def TwistForm.negIso (ω : TwistForm S) : BraceIso S (twist ω.neg) :=
  have hmul : ∀ a b : B, (⟨⟨a * b⟩⟩ : Twist ω.neg) = ⟨⟨a⟩⟩ * ⟨⟨b⟩⟩ := fun a b =>
    Twist.ext <| Twist.ext <| by
      rw [Twist.val_mul, Twist.val_mul, Twist.val_mul]
      change a * b = a * b * ω.toFun a b * (ω.toFun a b)⁻¹ * ω.toFun (a * b * ω.toFun a b) (ω.toFun a b)⁻¹
      rw [ω.inv_val_right, mul_one, mul_inv_cancel_right]
  ⟨⟨fun a => ⟨⟨a⟩⟩, hmul, fun a b => by
      change (⟨⟨S.circ a b⟩⟩ : Twist ω.neg) = ⟨⟨a⟩⟩ * ⟨(twist ω).lambdaFun ⟨a⟩ ⟨b⟩⟩
      rw [show (twist ω).lambdaFun ⟨a⟩ ⟨b⟩ = ⟨S.lambdaFun a b⟩ from
          Twist.ext (lambdaFun_twist _ _ _), ← hmul, circ_eq, lambdaAut_apply]⟩,
    fun x => x.val.val, fun _ => rfl, fun _ => rfl⟩

/-! ### Isomorphisms -/

theorem IsBraceMap.map_lambda {f : B → C} (hf : IsBraceMap S T f) (a b : B) :
    f (S.lambdaFun a b) = T.lambdaFun (f a) (f b) := by
  have h := hf.1 a (S.lambdaFun a b)
  rw [S.lambdaFun_apply, mul_inv_cancel_left, hf.2] at h
  rw [S.lambdaFun_apply, T.lambdaFun_apply, h, inv_mul_cancel_left]

theorem IsBraceMap.symm {f : B ≃ C} (hf : IsBraceMap S T f) : IsBraceMap T S f.symm :=
  ⟨fun a b => f.injective (by simp [hf.1]), fun a b => f.injective (by simp [hf.2])⟩

/-- Bijections that respect the first operation respect its commutativity. -/
theorem mul_comm_of_surjective {G H : Type*} [Mul G] [Mul H] {f : G → H} (hf : Function.Surjective f)
    (hmul : ∀ a b, f (a * b) = f a * f b) (h : ∀ a b : G, a * b = b * a) (a b : H) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  rw [← hmul, h, hmul]

/-- An isomorphism respects dual forms, if the values of the forms correspond. -/
theorem isBraceMap_twist {f : B → C} (hf : IsBraceMap S T f) {ω : TwistForm S} {ω' : TwistForm T}
    (h : ∀ a b, f (ω.toFun a b) = ω'.toFun (f a) (f b)) :
    IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩) := by
  have hmul : ∀ u v : Twist ω, (⟨f (u * v).val⟩ : Twist ω') = ⟨f u.val⟩ * ⟨f v.val⟩ :=
    fun u v => Twist.ext <| by rw [Twist.val_mul, Twist.val_mul, hf.1, hf.1, h]
  refine ⟨hmul, fun u v => ?_⟩
  change (⟨f (u * ⟨S.lambdaFun u.val v.val⟩).val⟩ : Twist ω') = ⟨f u.val⟩ * ⟨T.lambdaFun (f u.val) (f v.val)⟩
  rw [hmul, hf.map_lambda]

/-- The form on `C` that belongs to `ω` under an isomorphism `f : B → C`. -/
def TwistForm.map (ω : TwistForm S) (f : B ≃ C) (hf : IsBraceMap S T f) : TwistForm T :=
  have hg := hf.symm
  let fm : B ≃* C := MulEquiv.mk f hf.1
  { toFun := fun x y => f (ω.toFun (f.symm x) (f.symm y))
    mem_annihilator := fun x y => by
      have hz := ω.mem_annihilator (f.symm x) (f.symm y)
      refine ⟨Subgroup.mem_center_iff.mpr fun w => ?_, MulEquiv.ext fun w => ?_, fun w => ?_⟩ <;>
        obtain ⟨u, rfl⟩ := f.surjective w
      · rw [← hf.1, ← hf.1, ann_mul_comm hz]
      · rw [lambdaAut_apply, ← hf.map_lambda, ← S.lambdaAut_apply, hz.2.1]; rfl
      · rw [lambdaAut_apply, ← hf.map_lambda, ← S.lambdaAut_apply, hz.2.2]
    map_mul_left := fun x y w => by rw [hg.1, ω.map_mul_left, hf.1]
    map_mul_right := fun x y w => by rw [hg.1, ω.map_mul_right, hf.1]
    map_self := fun x => by rw [ω.map_self]; exact fm.map_one
    map_map := fun x y w => by rw [f.symm_apply_apply, ω.map_map]; exact fm.map_one
    map_lambda := fun a x y => by rw [hg.map_lambda, hg.map_lambda, ω.map_lambda] }

theorem TwistForm.IsDual.of_isBraceMap {ω : TwistForm S} (hω : ω.IsDual) {ω' : TwistForm T} {f : B ≃ C}
    (hf : IsBraceMap S T f) (hf' : IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩)) : ω'.IsDual := by
  have hs : Function.Surjective (fun u : Twist ω => (⟨f u.val⟩ : Twist ω')) := fun v =>
    ⟨⟨f.symm v.val⟩, Twist.ext (f.apply_symm_apply v.val)⟩
  refine ⟨fun h => mul_comm_of_surjective hs hf'.1 (hω.1 fun h1 => h ?_), fun h => ?_⟩
  · exact mul_comm_of_surjective f.surjective hf.1 h1
  · refine circ_comm_iff.mpr fun u v => ?_
    have hc := circ_comm_iff.mp (hω.2 fun h1 => h (circ_comm_iff.mpr fun a b => ?_))
    · obtain ⟨u, rfl⟩ := hs u
      obtain ⟨v, rfl⟩ := hs v
      rw [← hf'.2, hc, hf'.2]
    · obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      rw [← hf.2, ← hf.2, circ_comm_iff.mp h1]

theorem TwistForm.map_apply (ω : TwistForm S) (f : B ≃ C) (hf : IsBraceMap S T f) (a b : B) :
    f (ω.toFun a b) = (ω.map f hf).toFun (f a) (f b) := by
  change _ = f (ω.toFun (f.symm (f a)) (f.symm (f b)))
  rw [f.symm_apply_apply, f.symm_apply_apply]

theorem TwistForm.IsDual.map {ω : TwistForm S} (hω : ω.IsDual) (f : B ≃ C) (hf : IsBraceMap S T f) :
    (ω.map f hf).IsDual := hω.of_isBraceMap hf (isBraceMap_twist hf (ω.map_apply f hf))

theorem OneComm.of_isBraceMap (hS : S.OneComm) {f : B ≃ C} (hf : IsBraceMap S T f) : T.OneComm := by
  have h1 : (∀ a b : B, a * b = b * a) ↔ ∀ a b : C, a * b = b * a :=
    ⟨mul_comm_of_surjective f.surjective hf.1, mul_comm_of_surjective f.symm.surjective hf.symm.1⟩
  have h2 : (∀ a b, S.circ a b = S.circ b a) ↔ ∀ a b, T.circ a b = T.circ b a :=
    ⟨fun h a b => f.symm.injective (by rw [hf.symm.2, hf.symm.2, h]),
      fun h a b => f.injective (by rw [hf.2, hf.2, h])⟩
  rwa [OneComm, ← h1, circ_comm_iff, ← h2, ← circ_comm_iff]

section Iso
variable [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B)) (hS : S.OneComm)
include hB hodd hS

/-- The form `-ω` is dual for `B^ω`. -/
theorem TwistForm.IsDual.neg {ω : TwistForm S} (hω : ω.IsDual) : ω.neg.IsDual := by
  have hc := hω.comm_iff hB hodd hS
  refine ⟨fun h => ?_, fun h => circ_comm_iff.mpr fun u v => ?_⟩
  · exact mul_comm_of_surjective (fun v => ⟨_, ω.negIso.right_inv v⟩) ω.negIso.map_mul'
      (not_not.mp (hc.1.not.mp h))
  · have h1 := circ_comm_iff.mp (not_not.mp (hc.2.not.mp h))
    rw [← ω.negIso.right_inv u, ← ω.negIso.right_inv v, ← ω.negIso.map_circ', h1, ω.negIso.map_circ']

/-- The dual of the dual is `B`, by the identity map. -/
theorem TwistForm.IsDual.exists_braceIso {ω : TwistForm S} (hω : ω.IsDual) {ω' : TwistForm (twist ω)}
    (hω' : ω'.IsDual) : ∃ e : BraceIso S (twist ω'), ∀ a, (e.toFun a).val.val = a := by
  obtain rfl : ω' = ω.neg := hω'.unique (isPGroup_of_card_eq hB (card_twistElem ω))
    ((card_twistElem ω).symm ▸ hodd) (hω.oneComm hB hodd hS) (hω.neg hB hodd hS)
  exact ⟨ω.negIso, fun _ => rfl⟩

/-- An isomorphism of skew braces is an isomorphism of the duals. -/
theorem TwistForm.IsDual.isBraceMap_twist {ω : TwistForm S} (hω : ω.IsDual) {ω' : TwistForm T}
    (hω' : ω'.IsDual) (f : B ≃ C) (hf : IsBraceMap S T f) :
    IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩) := by
  have : Finite C := Finite.of_equiv B f
  have hcard := (Nat.card_congr f).symm
  obtain rfl : ω' = ω.map f hf := hω'.unique (isPGroup_of_card_eq hB hcard) (hcard.symm ▸ hodd)
    (hS.of_isBraceMap hf) (hω.map f hf)
  exact SkewBrace.isBraceMap_twist hf (ω.map_apply f hf)

/-- A bijection is an isomorphism of skew braces if and only if it is one of the duals. -/
theorem TwistForm.IsDual.isBraceMap_twist_iff {ω : TwistForm S} (hω : ω.IsDual) (hT : T.OneComm)
    {ω' : TwistForm T} (hω' : ω'.IsDual) (f : B ≃ C) :
    IsBraceMap S T f ↔ IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩) := by
  refine ⟨hω.isBraceMap_twist hB hodd hS hω' f, fun hg => ?_⟩
  have : Finite C := Finite.of_equiv B f
  have hcard := (Nat.card_congr f).symm
  have hBC : IsPGroup p C := isPGroup_of_card_eq hB hcard
  have h := (hω.neg hB hodd hS).isBraceMap_twist (isPGroup_of_card_eq hB (card_twistElem ω))
    ((card_twistElem ω).symm ▸ hodd) (hω.oneComm hB hodd hS) (hω'.neg hBC (hcard.symm ▸ hodd) hT)
    ⟨fun u => ⟨f u.val⟩, fun v => ⟨f.symm v.val⟩, fun u => Twist.ext (f.symm_apply_apply u.val),
      fun v => Twist.ext (f.apply_symm_apply v.val)⟩ hg
  -- Both double duals are the skew braces themselves.
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h1 := (congrArg (fun u : Twist ω.neg => (⟨⟨f u.val.val⟩⟩ : Twist ω'.neg)) (ω.negIso.map_mul' a b)).trans
      (h.1 _ _)
    exact congrArg (fun x => x.val.val) (h1.trans (ω'.negIso.map_mul' (f a) (f b)).symm)
  · have h1 := (congrArg (fun u : Twist ω.neg => (⟨⟨f u.val.val⟩⟩ : Twist ω'.neg)) (ω.negIso.map_circ' a b)).trans
      (h.2 _ _)
    exact congrArg (fun x => x.val.val) (h1.trans (ω'.negIso.map_circ' (f a) (f b)).symm)

end Iso

/-! ### Existence of the dual form if `⊙` is abelian: the form `-½c` -/

/-- The form `ω = -½c`, where `c` is the commutator of `(B, ⊕)` and takes its values in the annihilator. -/
def commForm (S : SkewBrace B) (h : ∀ a b : B, ⁅a, b⁆ ∈ S.annihilator) : TwistForm S where
  toFun u v := (half ⁅u, v⁆)⁻¹
  mem_annihilator u v := inv_mem (half_mem_ann (h u v))
  map_mul_left u v w := by
    rw [show ⁅u * v, w⁆ = ⁅u, w⁆ * ⁅v, w⁆ by
      rw [show ⁅u * v, w⁆ = u * (⁅v, w⁆ * (w * u⁻¹ * w⁻¹)) by simp [commutatorElement_def, mul_assoc],
        ← ann_mul_comm (h v w)]
      simp [commutatorElement_def, mul_assoc], half_inv_mul (h u w) (h v w)]
  map_mul_right u v w := by
    rw [show ⁅u, v * w⁆ = ⁅u, v⁆ * ⁅u, w⁆ by
      rw [show ⁅u, v * w⁆ = ⁅u, v⁆ * (v * ⁅u, w⁆ * v⁻¹) by simp [commutatorElement_def, mul_assoc],
        ann_mul_comm (h u w)]
      simp [mul_assoc], half_inv_mul (h u v) (h u w)]
  map_self u := by rw [commutatorElement_self, half, one_pow, inv_one]
  map_map u v w := by
    have hz : ⁅(half ⁅u, v⁆)⁻¹, w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (ann_mul_comm (inv_mem (half_mem_ann (h u v))) w).symm
    rw [hz, half, one_pow, inv_one]
  map_lambda a u v := by
    have hz : ⁅S.lambdaFun a u, S.lambdaFun a v⁆ = ⁅u, v⁆ := by
      rw [← S.lambdaAut_apply, ← S.lambdaAut_apply, ← map_commutatorElement, (h u v).2.2]
    rw [hz]

/-- With the form `-½c` the new sum is commutative (Baer). -/
theorem commForm_mul_comm (h : ∀ a b : B, ⁅a, b⁆ ∈ S.annihilator) (hodd : Odd (Nat.card B))
    (u v : Twist (commForm S h)) : u * v = v * u := by
  let ω := commForm S h
  have hsq : ω.toFun v.val u.val * ω.toFun v.val u.val = ⁅u.val, v.val⁆ := by
    change (half _)⁻¹ * (half _)⁻¹ = _
    rw [← mul_inv_rev, half_mul_half hodd, commutatorElement_inv]
  apply Twist.ext
  change u.val * v.val * ω.toFun u.val v.val = v.val * u.val * ω.toFun v.val u.val
  rw [ω.antisymm u.val v.val, mul_inv_eq_iff_eq_mul, mul_assoc, hsq,
    ann_mul_comm (h _ _)]
  simp [commutatorElement_def, mul_assoc]

theorem commForm_isDual (h : ∀ a b : B, ⁅a, b⁆ ∈ S.annihilator) (hodd : Odd (Nat.card B))
    (hS : ∀ a b : CircElem S, a * b = b * a) : (commForm S h).IsDual :=
  ⟨fun _ => commForm_mul_comm h hodd, fun hc => (hc hS).elim⟩

/-! ### Existence of the dual form if `⊕` is abelian -/

/-- A group with a central subgroup `K` of index `p²` is commutative, if two elements that generate it modulo `K`
commute. The homomorphism `χ` shows that `b` is not generated by `e` and `K`. -/
theorem mul_comm_of_index {G M : Type*} [Group G] [Finite G] [Group M] {K : Subgroup G}
    (hK : K ≤ Subgroup.center G) (hindex : K.index = p ^ 2) (χ : G →* M) (hχ : K ≤ χ.ker) {e b : G}
    (he : e ∈ χ.ker) (heK : e ∉ K) (hb : b ∉ χ.ker) (h : e * b = b * e) (x y : G) : x * y = y * x := by
  have hlt : ∀ {H : Subgroup G}, K < H → H.index ∣ p := fun {H} hH => by
    obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow Fact.out).mp (hindex ▸ Subgroup.index_dvd_of_le hH.le)
    have : i ≠ 2 := fun hi => (Subgroup.index_strictAnti hH).ne (by rw [h, hi, hindex])
    exact h ▸ (pow_dvd_pow p (by omega : i ≤ 1)).trans (pow_one p).dvd
  have he1 : e ∈ K ⊔ Subgroup.zpowers e := Subgroup.mem_sup_right (Subgroup.mem_zpowers e)
  have hK1 : K < K ⊔ Subgroup.zpowers e := lt_of_le_of_ne le_sup_left fun h => heK (h ▸ he1)
  have hC : Subgroup.centralizer {e} = ⊤ := by
    have hle : K ⊔ Subgroup.zpowers e < Subgroup.centralizer {e} := by
      refine lt_of_le_of_ne (sup_le (hK.trans (Subgroup.center_le_centralizer _)) ?_) fun h1 => hb ?_
      · exact Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
      · exact sup_le hχ (Subgroup.zpowers_le.mpr he)
          (h1 ▸ Subgroup.mem_centralizer_singleton_iff.mpr h.symm)
    refine Subgroup.index_eq_one.mp (((Nat.dvd_prime Fact.out).mp (hlt (hK1.trans hle))).resolve_right fun h1 => ?_)
    exact absurd (Nat.le_of_dvd (Fact.out : p.Prime).pos (hlt hK1)) (not_le.mpr (h1 ▸ Subgroup.index_strictAnti hle))
  have hec : e ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (hC ▸ Subgroup.mem_top g)
  have : IsCyclic (G ⧸ Subgroup.center G) :=
    isCyclic_of_card_dvd_prime (p := p) (hlt (lt_of_le_of_ne hK fun h => heK (h ▸ hec)))
  exact isMulCommutative_iff.mp (isMulCommutative_of_isCyclic_quotient_center_self G) x y

/-- The determinant form on a plane over `𝔽_p`, for a basis that starts with a given vector `e`. -/
theorem exists_det_form {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (hV : Nat.card V = p ^ 2) {e : V}
    (he : e ≠ 0) : ∃ (d : V →+ V →+ ZMod p) (b : V), (∀ v, d v v = 0) ∧ d e b = 1 ∧
      ∀ (g : V →+ V) (k : ℕ), (∀ v, g^[p ^ k] v = v) → ∀ u v, d (g u) (g v) = d u v := by
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  have hrank : Module.finrank (ZMod p) V = 2 := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [hV, Nat.card_zmod] at h1
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
  obtain ⟨b, hb⟩ := exists_linearIndependent_pair_of_one_lt_finrank (by rw [hrank]; norm_num) he
  let β := basisOfLinearIndependentOfCardEqFinrank hb (by simp [hrank])
  have hβ : ⇑β = ![e, b] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  have hdet : ∀ u v, β.det ![u, v] = β.coord 0 u * β.coord 1 v - β.coord 0 v * β.coord 1 u := fun u v => by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]; rfl
  refine ⟨AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => β.det ![u, v]) fun v w => ?_) fun u v => ?_, b,
    fun v => ?_, ?_, fun g k hg u v => ?_⟩
  · simp only [hdet, map_add]; ring
  · ext w; change β.det _ = β.det _ + β.det _; simp only [hdet, map_add]; ring
  · change β.det _ = 0; rw [hdet]; ring
  · change β.det _ = 1; rw [← hβ, β.det_self]
  · change β.det ![g u, g v] = β.det ![u, v]
    let f : V →ₗ[ZMod p] V := g.toZModLinearMap p
    have hf : f ^ p ^ k = 1 := LinearMap.ext fun v => (pow_apply_eq_iterate f _ v).trans (hg v)
    have h1 : LinearMap.det f = 1 := by
      rw [← ZMod.pow_card_pow (n := k) (LinearMap.det f), ← map_pow, hf, map_one]
    rw [show ![g u, g v] = f ∘ ![u, v] by ext i; fin_cases i <;> rfl, β.det_comp, h1, one_mul]

/-- **Existence.** Let `(B, ⊕)` be abelian. Suppose that `Z` is an invariant subgroup with `B / Z ≅ C_p²` that is
central for `⊙`, and that the commutators of `⊙` lie in a subgroup `T ≤ Z` of the annihilator of order `p`.
Then some form with values in `T`, trivial on `Z`, makes `⊙` commutative. Proof: take a class `e ≠ 1` modulo `Z` that is fixed by all `λ_a`, and
`ω(u, v) = det(u, v) t`. The element `t ∈ T` is chosen such that `e` commutes with a second generator. -/
theorem exists_twist_circ_comm [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B))
    (hadd : ∀ a b : B, a * b = b * a) {Z T : Subgroup B} (hZ : Z.index = p ^ 2) (hpow : ∀ x : B, x ^ p ∈ Z)
    (hinv : ∀ x, ∀ z ∈ Z, S.lambdaFun x z ∈ Z) (hcirc : ∀ z ∈ Z, ∀ a, S.circ z a = S.circ a z)
    (hT : Nat.card T = p) (hTZ : T ≤ Z) (hTA : T ≤ S.annihilator) (hcomm : ∀ a b, S.circComm a b ∈ T) :
    ∃ ω : TwistForm S, (∀ u v, ω.toFun u v ∈ T) ∧ (∀ z ∈ Z, ∀ a, ω.toFun z a = 1) ∧
      ∀ u v, (twist ω).circ u v = (twist ω).circ v u := by
  have hp : p.Prime := Fact.out
  have : Z.Normal := ⟨fun z hz g => by rwa [hadd g, mul_inv_cancel_right]⟩
  let : CommGroup (B ⧸ Z) := { (inferInstance : Group (B ⧸ Z)) with
    mul_comm := by rintro ⟨a⟩ ⟨b⟩; exact congrArg (QuotientGroup.mk (s := Z)) (hadd a b) }
  let : Module (ZMod p) (Additive (B ⧸ Z)) := AddCommGroup.zmodModule (n := p) <| by
    rintro ⟨x⟩; exact (QuotientGroup.eq_one_iff (N := Z) _).mpr (hpow x)
  let π : B → Additive (B ⧸ Z) := fun b => Additive.ofMul (b : B ⧸ Z)
  have hπ : ∀ a b, π (a * b) = π a + π b := fun _ _ => rfl
  have hπ0 : ∀ {z}, z ∈ Z ↔ π z = 0 := fun {z} => (QuotientGroup.eq_one_iff (N := Z) z).symm
  -- The class `e` and the determinant form.
  obtain ⟨e, he, hfix⟩ := exists_fixed_class (S := S) hB Z
    (fun h => by rw [h, Subgroup.index_top] at hZ; exact (Nat.one_lt_pow two_ne_zero hp.one_lt).ne hZ) hinv
  replace hfix : ∀ x, π (S.lambdaFun x e) = π e := fun x => (QuotientGroup.eq.mpr (hfix x)).symm
  obtain ⟨d, b, hself, hdb, hdet⟩ := exists_det_form (p := p) (V := Additive (B ⧸ Z)) hZ (fun h => he (hπ0.mpr h))
  obtain ⟨b, rfl⟩ : ∃ b', π b' = b := QuotientGroup.mk_surjective b
  have hanti : ∀ u v, d v u = - d u v := fun u v => by
    have h := hself (u + v)
    simp only [map_add, add_apply, hself, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hlam : ∀ x u v, d (π (S.lambdaFun x u)) (π (S.lambdaFun x v)) = d (π u) (π v) := fun x u v => by
    obtain ⟨k, hk⟩ := (isPGroup_of_card_eq hB (card_circElem S)) ⟨x⟩
    have hk' : S.lambdaAut x ^ p ^ k = 1 := by
      let L : CircElem S →* MulAut B := ⟨⟨fun a => S.lambdaAut a.val, S.lambdaAut_circOne⟩, fun a b => S.lambdaAut_circ _ _⟩
      change (L ⟨x⟩) ^ p ^ k = 1
      rw [← map_pow, hk, map_one]
    let g := MonoidHom.toAdditive (QuotientGroup.map Z Z (S.lambdaAut x).toMonoidHom (hinv x))
    have hg : ∀ (n : ℕ) (b : B), g^[n] (π b) = π ((S.lambdaAut x ^ n) b) := fun n b => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
    refine hdet g k (fun v => ?_) (π u) (π v)
    obtain ⟨v, rfl⟩ : ∃ v', π v' = v := QuotientGroup.mk_surjective v
    rw [hg, hk', MulAut.one_apply]
  -- The powers of `t`, as a homomorphism on `𝔽_p`.
  let t : B := half (S.circComm b e)
  have ht : t ∈ T := pow_mem (hcomm b e) _
  have htp : t ^ p = 1 := by
    rw [← hT]; exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨t, ht⟩ : T)))
  let τ : ZMod p →+ Additive B := ZMod.lift p ⟨zmultiplesHom _ (Additive.ofMul t), by
    change t ^ (p : ℤ) = 1; rw [zpow_natCast, htp]⟩
  have hτ1 : (τ 1).toMul = t := by
    rw [← Int.cast_one, show τ ((1 : ℤ) : ZMod p) = _ from ZMod.lift_coe ..]; exact zpow_one t
  have hτT : ∀ k, (τ k).toMul ∈ T := fun k => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
    rw [show τ (n : ZMod p) = _ from ZMod.lift_coe ..]; exact zpow_mem ht n
  let ω : TwistForm S :=
    { toFun := fun u v => (τ (d (π u) (π v))).toMul
      mem_annihilator := fun u v => hTA (hτT _)
      map_mul_left := fun u v w => by rw [hπ, map_add, add_apply, map_add]; rfl
      map_mul_right := fun u v w => by rw [hπ, map_add, map_add]; rfl
      map_self := fun u => by rw [hself, map_zero]; rfl
      map_map := fun u v w => by
        rw [hπ0.mp (hTZ (hτT _)), map_zero, zero_apply, map_zero]; rfl
      map_lambda := fun a u v => by rw [hlam] }
  have hωZ : ∀ z ∈ Z, ∀ a, ω.toFun z a = 1 := fun z hz a => by
    change (τ (d (π z) (π a))).toMul = 1
    rw [hπ0.mp hz, map_zero, zero_apply, map_zero]; rfl
  refine ⟨ω, fun _ _ => hτT _, hωZ, circ_comm_iff.mp ?_⟩
  -- `u ↦ det(e, u)` is also a homomorphism for the new second operation.
  let χ : CircElem (twist ω) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun u => Multiplicative.ofAdd (d (π e) (π u.val.val))) fun u v => by
      change Multiplicative.ofAdd (d (π e) (π (u.val.val * S.lambdaFun u.val.val v.val.val * ω.toFun _ _))) = _
      rw [hπ, hπ, hπ0.mp (hTZ (hτT _)), add_zero, map_add]
      nth_rw 2 [← hfix u.val.val]
      rw [hlam]; rfl
  let K : Subgroup (CircElem (twist ω)) :=
    { carrier := {x | x.val.val ∈ Z}
      one_mem' := Z.one_mem
      mul_mem' := fun {x y} hx hy => mul_mem (mul_mem hx (hinv _ _ hy)) (hTZ (hτT _))
      inv_mem' := fun {x} hx => by
        change S.circInv x.val.val ∈ Z
        have h : S.lambdaFun (S.circInv x.val.val) x.val.val = (S.circInv x.val.val)⁻¹ := by
          simp [S.inv_circ, S.circOne_eq_one]
        exact inv_mem_iff.mp (h ▸ hinv _ _ hx) }
  have hKcard : Nat.card K = Nat.card Z :=
    Nat.card_congr ⟨fun x => ⟨x.val.val.val, x.2⟩, fun z => ⟨⟨⟨z.val⟩⟩, z.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hKindex : K.index = p ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Z)) ?_
    rw [← hZ, Z.index_mul_card, ← hKcard, K.index_mul_card, card_circElem, card_twistElem]
  have hKcenter : K ≤ Subgroup.center (CircElem (twist ω)) := fun z hz =>
    Subgroup.mem_center_iff.mpr fun a => CircElem.ext <| Twist.ext <| by
      change ((twist ω).circ a.val z.val).val = ((twist ω).circ z.val a.val).val
      rw [val_circ_twist, val_circ_twist, hωZ _ hz, ω.antisymm, hωZ _ (hinv _ _ hz), inv_one, mul_one,
        mul_one, hcirc _ hz]
  refine mul_comm_of_index (p := p) hKcenter hKindex χ (e := ⟨⟨e⟩⟩) (b := ⟨⟨b⟩⟩)
    (fun z hz => ?_) ?_ he (fun h => ?_) (CircElem.ext <| Twist.ext ?_)
  · change Multiplicative.ofAdd (d (π e) (π z.val.val)) = 1
    rw [hπ0.mp hz, map_zero]; rfl
  · exact congrArg Multiplicative.ofAdd (hself _)
  · exact one_ne_zero (hdb.symm.trans (congrArg Multiplicative.toAdd h))
  · change ((twist ω).circ ⟨e⟩ ⟨b⟩).val = ((twist ω).circ ⟨b⟩ ⟨e⟩).val
    have hbe := circ_eq_circComm_mul (hTA (hcomm b e))
    have h1 : π (S.lambdaFun e b) = π b := by
      have h := congrArg π hbe
      rw [hπ, hπ0.mp (hTZ (hcomm b e)), zero_add, circ_eq, circ_eq, lambdaAut_apply, lambdaAut_apply, hπ, hπ,
        hfix, add_comm (π b)] at h
      exact (add_left_cancel h).symm
    have h2 : ω.toFun e (S.lambdaFun e b) = t := by
      change (τ (d (π e) (π (S.lambdaFun e b)))).toMul = t
      rw [h1, hdb, hτ1]
    have h3 : ω.toFun b (S.lambdaFun b e) = t⁻¹ := by
      change (τ (d (π b) (π (S.lambdaFun b e)))).toMul = t⁻¹
      rw [hfix, hanti (π e), hdb, map_neg, toMul_neg, hτ1]
    rw [val_circ_twist, val_circ_twist, h2, h3, hbe, ← half_mul_half hodd (S.circComm b e), mul_assoc,
      mul_assoc, hadd (S.circ e b) t⁻¹, mul_inv_cancel_left, hadd]

end SkewBraces.SkewBrace
