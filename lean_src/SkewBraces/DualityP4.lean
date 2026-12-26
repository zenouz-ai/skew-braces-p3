import SkewBraces.RecognitionP4
import SkewBraces.TheoremB

/-!
# The duality in one direction at order `p⁴`

Let `B` be a skew brace of order `p⁴` with `(B, ⊙)` abelian and `(B, ⊕) ≅ M₁ × C_p`. The form `-½c`, where `c` is the
commutator of `⊕`, gives a skew brace with the two groups exchanged and the same maps `λ_a`. This map is
injective up to isomorphism (`isBraceMap_iff`).
-/

open scoped commutatorElement IsMulCommutative

noncomputable section
namespace SkewBraces.SkewBrace

open OrderP3 OrderP4

variable {p : ℕ} [Fact p.Prime] {B C : Type*} [Group B] [Group C] {S : SkewBrace B} {T : SkewBrace C}

theorem card_circElem (S : SkewBrace B) : Nat.card (CircElem S) = Nat.card B :=
  Nat.card_congr ⟨CircElem.val, CircElem.mk, fun _ => rfl, fun _ => rfl⟩

theorem card_twistElem (ω : TwistForm S) : Nat.card (Twist ω) = Nat.card B :=
  Nat.card_congr ⟨Twist.val, Twist.mk, fun _ => rfl, fun _ => rfl⟩

/-! ### Uniqueness -/

/-- **Uniqueness (8.4).** Let `δ` be an alternating biadditive form on a finite `p`-group `(B, ⊕)`, `p` odd, that is
`λ`-invariant and does not see the difference of `a ⊙ b` and `b ⊙ a`. If `δ(a, λ_a b) = δ(b, λ_b a)` for all
`a, b`, then `δ` is trivial. Proof: otherwise the `p`-group `(B, ⊙)` fixes a class `b ≠ 1` modulo the
radical, and then `δ(a, b) = δ(b, a) = δ(a, b)⁻¹` for all `a`. -/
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
  have hRlam : ∀ x, R ≤ R.comap (S.lambdaAut x).toMonoidHom := fun x b hb => hR.mpr fun a => by
    obtain ⟨a', rfl⟩ := S.lambdaFun_surjective x a
    exact (hinv x a' b).trans (hR.mp hb a')
  by_contra hne
  have hbR : b ∉ R := fun hb => hne (hR.mp hb a)
  have : Nontrivial (B ⧸ R) := ⟨(b : B ⧸ R), 1, fun h => hbR ((QuotientGroup.eq_one_iff b).mp h)⟩
  have hdvd : p ∣ Nat.card (B ⧸ R) := by
    obtain ⟨n, hn, h⟩ := (hB.to_quotient R).nontrivial_iff_card.mp inferInstance
    exact h ▸ dvd_pow_self p hn.ne'
  -- `(B, ⊙)` acts on `B / R` by the maps `λ_x`.
  let : MulAction (CircElem S) (B ⧸ R) :=
    { smul := fun x => QuotientGroup.map R R (S.lambdaAut x.val).toMonoidHom (hRlam x.val)
      one_smul := by
        rintro ⟨b⟩
        exact congrArg (QuotientGroup.mk (s := R)) (DFunLike.congr_fun S.lambdaAut_circOne b)
      mul_smul := by
        rintro x y ⟨b⟩
        exact congrArg (QuotientGroup.mk (s := R)) (S.lambdaFun_comp x.val y.val b).symm }
  have hC : IsPGroup p (CircElem S) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hB
    exact IsPGroup.of_card ((card_circElem S).trans hn)
  obtain ⟨c, hc, hc1⟩ := hC.exists_fixed_point_of_prime_dvd_card_of_fixed_point (B ⧸ R) hdvd
    (a := 1) fun x => map_one (QuotientGroup.map R R (S.lambdaAut x.val).toMonoidHom (hRlam x.val))
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  refine hc1 ((QuotientGroup.eq_one_iff c).mpr (hR.mpr fun a => ?_)).symm
  -- `λ_a c` and `c` agree modulo the radical.
  have hfix : ∀ x a, δ x (S.lambdaFun a c) = δ x c := fun x a => by
    have h := hR.mp ((QuotientGroup.eq (s := R)).mp (hc ⟨a⟩).symm) x
    have h2 := hright x c (c⁻¹ * S.lambdaFun a c)
    rw [mul_inv_cancel_left] at h2
    exact h2.trans (by rw [show δ x (c⁻¹ * S.lambdaFun a c) = 1 from h, mul_one])
  have h1 : δ a c = δ c a := by
    have h := hcomm c a c
    rw [circ_eq, circ_eq, hright, hright, hself, one_mul, S.lambdaAut_apply, S.lambdaAut_apply,
      hfix, hself, mul_one, ← hsymm, hfix] at h
    exact h.symm
  have h2 := hself (a * c)
  rw [hleft, hright, hright, hself, hself, one_mul, mul_one, ← h1] at h2
  exact hZ _ h2

/-! ### Twisting a skew brace whose second group is abelian -/

theorem twistVal_mem_center (ω : TwistForm S) (u v : B) :
    (⟨ω.toFun u v⟩ : Twist ω) ∈ Subgroup.center (Twist ω) :=
  (mem_annihilator_twist ω (ω.mem_annihilator u v) (ω.map_map u v)).1

/-- The values of a form `ω`, as central elements of the twisted additive group. -/
def twistVal (ω : TwistForm S) (u v : Twist ω) : Subgroup.center (Twist ω) :=
  ⟨⟨ω.toFun u.val v.val⟩, twistVal_mem_center ω u.val v.val⟩

section twistVal
variable (ω : TwistForm S) (u v w : Twist ω)

theorem twistVal_mul_left : twistVal ω (u * v) w = twistVal ω u w * twistVal ω v w :=
  Subtype.ext <| Twist.ext <| by
    change ω.toFun (u.val * v.val * ω.toFun u.val v.val) w.val =
      ω.toFun u.val w.val * ω.toFun v.val w.val * ω.toFun (ω.toFun u.val w.val) (ω.toFun v.val w.val)
    rw [ω.map_mul_left, ω.map_mul_left, ω.map_map, ω.map_map]

theorem twistVal_antisymm : twistVal ω u v = (twistVal ω v u)⁻¹ :=
  Subtype.ext <| Twist.ext <| ω.antisymm u.val v.val

theorem twistVal_mul_right : twistVal ω u (v * w) = twistVal ω u v * twistVal ω u w := by
  rw [twistVal_antisymm, twistVal_mul_left, mul_inv, ← twistVal_antisymm, ← twistVal_antisymm]

theorem twistVal_self : twistVal ω u u = 1 := Subtype.ext <| Twist.ext <| ω.map_self u.val

theorem twistVal_lambda : twistVal ω ((twist ω).lambdaFun w u) ((twist ω).lambdaFun w v) =
    twistVal ω u v :=
  Subtype.ext <| Twist.ext <| by
    change ω.toFun ((twist ω).lambdaFun w u).val ((twist ω).lambdaFun w v).val = _
    rw [lambdaFun_twist, lambdaFun_twist, ω.map_lambda]; rfl

theorem twistVal_twistVal : twistVal ω w (twistVal ω u v) = 1 := by
  rw [twistVal_antisymm, inv_eq_one]
  exact Subtype.ext <| Twist.ext <| ω.map_map u.val v.val w.val

/-- The commutator of the new second operation: `ω(a, λ_a b) ⊖ ω(b, λ_b a)`, see (8.5). -/
def twistComm : Subgroup.center (Twist ω) :=
  twistVal ω u ((twist ω).lambdaFun u v) * (twistVal ω v ((twist ω).lambdaFun v u))⁻¹

theorem twistVal_twistComm : twistVal ω w (twistComm ω u v) = 1 := by
  have h : ∀ x y : Subgroup.center (Twist ω), twistVal ω w x = 1 → twistVal ω w y = 1 →
      twistVal ω w (x * y⁻¹ : Subgroup.center (Twist ω)) = 1 := fun x y hx hy => by
    let f := MonoidHom.mk' (twistVal ω w) (twistVal_mul_right ω w)
    change f (x.val * y.val⁻¹) = 1
    rw [map_mul, map_inv, show f x = 1 from hx, show f y = 1 from hy, inv_one, one_mul]
  exact h _ _ (twistVal_twistVal ω ..) (twistVal_twistVal ω ..)

variable {ω} in
theorem mul_twistVal {x y : Twist ω} (h : twistVal ω x y = 1) : x * y = ⟨x.val * y.val⟩ :=
  Twist.ext <| by
    rw [Twist.val_mul, show ω.toFun x.val y.val = 1 from congrArg (fun z => z.val.val) h, mul_one]

/-- `a ⊕ b` in `B` is the new sum minus `ω(a, b)`. -/
theorem mk_mul_eq : (⟨u.val * v.val⟩ : Twist ω) = u * v * (twistVal ω u v : Twist ω)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  have h : twistVal ω ⟨u.val * v.val⟩ (twistVal ω u v) = 1 := twistVal_twistVal ω ..
  rw [mul_twistVal h]; rfl

theorem twist_circ_comm (hS : ∀ a b, S.circ a b = S.circ b a) :
    (twist ω).circ u v = (twist ω).circ v u * twistComm ω u v := by
  have key : ∀ a b : Twist ω, (⟨S.circ a.val b.val⟩ : Twist ω) =
      (twist ω).circ a b * (twistVal ω a ((twist ω).lambdaFun a b) : Twist ω)⁻¹ := fun a b => by
    rw [circ_eq (S := twist ω), lambdaAut_apply, ← mk_mul_eq, lambdaFun_twist, circ_eq]; rfl
  have h := (key u v).symm.trans ((congrArg Twist.mk (hS u.val v.val)).trans (key v u))
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h, mul_assoc, twistComm, mul_comm (twistVal ω u _)]; rfl

end twistVal

/-- Squares in the centre of the twisted group, for a group of odd order. -/
private theorem center_eq_one [Finite B] (hodd : Odd (Nat.card B)) (ω : TwistForm S)
    (z : Subgroup.center (Twist ω)) (h : z * z = 1) : z = 1 := by
  rw [← card_twistElem ω] at hodd
  exact Subtype.ext (eq_of_sq_eq hodd ((congrArg Subtype.val h).trans (mul_one _).symm))

private theorem isPGroup_twist (hB : IsPGroup p B) [Finite B] (ω : TwistForm S) :
    IsPGroup p (Twist ω) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hB
  exact IsPGroup.of_card ((card_twistElem ω).trans hn)

/-- If `(B, ⊙)` and `(C, ⊙)` are abelian `p`-groups, `p` odd, then a bijection that is an isomorphism of twisted
skew braces is already an isomorphism of the skew braces themselves. -/
theorem isBraceMap_of_twist [Finite B] (hB : IsPGroup p B) (hodd : Odd (Nat.card B))
    (hS : ∀ a b, S.circ a b = S.circ b a) (hT : ∀ a b, T.circ a b = T.circ b a)
    (ω : TwistForm S) (ω' : TwistForm T) (f : B ≃ C)
    (hf : IsBraceMap (twist ω) (twist ω') (fun u => ⟨f u.val⟩)) : IsBraceMap S T f := by
  have : Finite (Twist ω) := Finite.of_injective Twist.val fun _ _ => Twist.ext
  let g : Twist ω ≃* Twist ω' := MulEquiv.mk ⟨fun u => ⟨f u.val⟩, fun v => ⟨f.symm v.val⟩,
    fun u => Twist.ext (f.symm_apply_apply u.val), fun v => Twist.ext (f.apply_symm_apply v.val)⟩ hf.1
  have hg : ∀ u v, g ((twist ω).circ u v) = (twist ω').circ (g u) (g v) := hf.2
  have hglam : ∀ u v, g ((twist ω).lambdaFun u v) = (twist ω').lambdaFun (g u) (g v) := fun u v => by
    rw [lambdaFun_apply, map_mul, map_inv, hg]; rfl
  let gz : Subgroup.center (Twist ω) ≃* Subgroup.center (Twist ω') := Subgroup.centerCongr g
  have hgz : ∀ z, ((gz z : Subgroup.center (Twist ω')) : Twist ω') = g z := fun _ => rfl
  -- `g` respects the commutators of the new second operations.
  have hcomm : ∀ u v, gz (twistComm ω u v) = twistComm ω' (g u) (g v) := fun u v => by
    have h := congrArg g (twist_circ_comm ω u v hS)
    rw [map_mul, hg, hg, twist_circ_comm ω' (g u) (g v) hT] at h
    exact Subtype.ext (mul_left_cancel h).symm
  let F (u v : Twist ω) : Subgroup.center (Twist ω) := gz.symm (twistVal ω' (g u) (g v))
  have hδ : ∀ u v, twistVal ω u v * (F u v)⁻¹ = 1 := form_eq_one (S := twist ω)
    (isPGroup_twist hB ω) (center_eq_one hodd ω) (fun u v => twistVal ω u v * (F u v)⁻¹)
    (fun a b c => by
      simp only [F, map_mul, twistVal_mul_left, mul_inv]; exact mul_mul_mul_comm ..)
    (fun a b c => by
      simp only [F, map_mul, twistVal_mul_right, mul_inv]; exact mul_mul_mul_comm ..)
    (fun a => by simp only [F, twistVal_self, map_one, inv_one, mul_one])
    (fun x a b => by simp only [F, hglam, twistVal_lambda])
    (fun x a b => by
      have h : F x (twistComm ω a b) = 1 := by
        simp only [F]
        rw [← hgz, hcomm, twistVal_twistComm, map_one]
      have h2 : F x ((twist ω).circ b a * twistComm ω a b) = F x ((twist ω).circ b a) := by
        rw [← mul_one (F x ((twist ω).circ b a)), ← h]
        simp only [F, map_mul, twistVal_mul_right]
      rw [twist_circ_comm ω a b hS, h2, twistVal_mul_right, twistVal_twistComm, mul_one])
    (fun a b => by
      have h : F a ((twist ω).lambdaFun a b) * (F b ((twist ω).lambdaFun b a))⁻¹ =
          twistComm ω a b := by
        rw [← gz.symm_apply_apply (twistComm ω a b), hcomm]
        simp only [F, hglam, twistComm, map_mul, map_inv]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_div_eq_div, div_eq_mul_inv,
        div_eq_mul_inv]
      exact h.symm)
  have hval : ∀ u v, g (twistVal ω u v) = twistVal ω' (g u) (g v) := fun u v => by
    rw [mul_inv_eq_one.mp (hδ u v), ← hgz]
    exact congrArg Subtype.val (gz.apply_symm_apply _)
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => by
    have h := congrArg g (mk_mul_eq ω ⟨a⟩ ⟨b⟩)
    rw [map_mul, map_mul, map_inv, hval, ← mk_mul_eq] at h
    exact congrArg Twist.val h
  refine ⟨hmul, fun a b => ?_⟩
  have h : f (S.lambdaFun a b) = T.lambdaFun (f a) (f b) := by
    have h := congrArg Twist.val (hglam ⟨a⟩ ⟨b⟩)
    rw [lambdaFun_twist] at h
    exact (congrArg f (lambdaFun_twist (ω := ω) ⟨a⟩ ⟨b⟩)).symm.trans h
  rw [circ_eq, circ_eq, hmul, lambdaAut_apply, h, lambdaAut_apply]

/-! ### The form `-½c` -/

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

/-- An isomorphism of skew braces is an isomorphism of the twists by `-½c`. -/
theorem isBraceMap_commForm (hS : ∀ a b : B, ⁅a, b⁆ ∈ S.annihilator)
    (hT : ∀ a b : C, ⁅a, b⁆ ∈ T.annihilator) (f : B ≃ C) (hf : IsBraceMap S T f) :
    IsBraceMap (twist (commForm S hS)) (twist (commForm T hT)) (fun u => ⟨f u.val⟩) := by
  let fm : B ≃* C := MulEquiv.mk f hf.1
  have hω : ∀ a b, f ((commForm S hS).toFun a b) = (commForm T hT).toFun (f a) (f b) := fun a b => by
    change fm (half ⁅a, b⁆)⁻¹ = (half ⁅fm a, fm b⁆)⁻¹
    rw [map_inv, half, half, map_pow, Nat.card_congr f, map_commutatorElement]
  have hmul : ∀ u v : Twist (commForm S hS),
      (⟨f (u * v).val⟩ : Twist (commForm T hT)) = ⟨f u.val⟩ * ⟨f v.val⟩ :=
    fun u v => Twist.ext <| by rw [Twist.val_mul, Twist.val_mul, hf.1, hf.1, hω]
  have hlam : ∀ a b, f (S.lambdaFun a b) = T.lambdaFun (f a) (f b) := fun a b => by
    change fm (a⁻¹ * S.circ a b) = (f a)⁻¹ * T.circ (f a) (f b)
    rw [map_mul, map_inv]; exact congrArg ((f a)⁻¹ * ·) (hf.2 a b)
  refine ⟨hmul, fun u v => ?_⟩
  change (⟨f (u * ⟨S.lambdaFun u.val v.val⟩).val⟩ : Twist (commForm T hT)) =
    ⟨f u.val⟩ * ⟨T.lambdaFun (f u.val) (f v.val)⟩
  rw [hmul, hlam]

/-! ### Skew braces with groups `C_p⁴` and `M₁ × C_p` -/

/-- What we use about a skew brace with `(B, ⊙) ≅ C_p⁴` and `(B, ⊕) ≅ M₁ × C_p`. -/
structure IsAbelianOverM1xCp (p : ℕ) (S : SkewBrace B) : Prop where
  circ_comm : ∀ a b, S.circ a b = S.circ b a
  card : Nat.card B = p ^ 4
  exp : ∀ a : B, a ^ p = 1
  card_commutator : Nat.card (commutator B) = p
  commutator_le : commutator B ≤ Subgroup.center B

namespace IsAbelianOverM1xCp
variable (h : IsAbelianOverM1xCp p S)
include h

omit [Fact p.Prime] in
theorem isPGroup : IsPGroup p B := IsPGroup.of_card h.card

theorem finite : Finite B :=
  Nat.finite_of_card_ne_zero (h.card ▸ pow_ne_zero 4 (Fact.out : p.Prime).ne_zero)

theorem odd (hp : 3 < p) : Odd (Nat.card B) := by
  rw [h.card]; exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow

/-- The commutator subgroup `T` of `(B, ⊕)` lies in the annihilator. Proof: `T` has order `p`, so the `p`-group of
all `λ_a` acts trivially on it. For `z ∈ T`, `z ⊙ a = a ⊙ z` then gives `λ_z = 1`. -/
theorem commutator_le_annihilator : commutator B ≤ S.annihilator := by
  have := h.finite
  let : MulAction (CircElem S) (commutator B) :=
    { smul := fun x t => ⟨S.lambdaAut x.val t, by
        have := Subgroup.mem_map_of_mem (S.lambdaAut x.val).toMonoidHom t.2
        rwa [Subgroup.characteristic_iff_map_eq.mp inferInstance (S.lambdaAut x.val)] at this⟩
      one_smul := fun t => Subtype.ext (DFunLike.congr_fun S.lambdaAut_circOne t.val)
      mul_smul := fun x y t => Subtype.ext (S.lambdaFun_comp x.val y.val t.val).symm }
  have hC : IsPGroup p (CircElem S) := IsPGroup.of_card ((card_circElem S).trans h.card)
  obtain ⟨t, ht, ht1⟩ := hC.exists_fixed_point_of_prime_dvd_card_of_fixed_point (commutator B)
    (dvd_of_eq h.card_commutator.symm) (a := 1) fun x => Subtype.ext (map_one (S.lambdaAut x.val))
  have hfix : ∀ z ∈ commutator B, ∀ a, S.lambdaAut a z = z := fun z hz a => by
    obtain ⟨n, hn⟩ := mem_zpowers_of_prime_card h.card_commutator (g' := ⟨z, hz⟩) ht1.symm
    rw [← show (t : B) ^ n = z from congrArg Subtype.val hn, map_zpow,
      show S.lambdaAut a t = t from congrArg Subtype.val (ht ⟨a⟩)]
  refine fun z hz => ⟨h.commutator_le hz, MulEquiv.ext fun a => ?_, hfix z hz⟩
  have h1 := h.circ_comm z a
  rw [circ_eq, circ_eq, hfix z hz, Subgroup.mem_center_iff.mp (h.commutator_le hz) a] at h1
  exact mul_left_cancel h1

theorem comm_mem (a b : B) : ⁅a, b⁆ ∈ S.annihilator := h.commutator_le_annihilator
  (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

/-- The form `-½c` for these skew braces. -/
def form : TwistForm S := commForm S h.comm_mem

theorem twist_pow (u : Twist h.form) : u ^ p = 1 := Twist.ext ((twist_pow_val _ u p).trans (h.exp _))

/-- The new additive group is `C_p⁴`. -/
theorem nonempty_twist_mulEquiv (hp : 3 < p) : Nonempty (Twist h.form ≃* CpFourth p) := by
  let : CommGroup (Twist h.form) :=
    { (inferInstance : Group (Twist h.form)) with
      mul_comm := commForm_mul_comm h.comm_mem (h.odd hp) }
  exact nonempty_mulEquiv_CpFourth ((card_twistElem _).trans h.card) h.twist_pow

/-- The new second group is not abelian: otherwise `ω` would be trivial by uniqueness. -/
theorem twist_circ_not_comm (hp : 3 < p) :
    ¬ ∀ a b, (twist h.form).circ a b = (twist h.form).circ b a := fun hc => by
  have := h.finite
  have : Finite (Twist h.form) := Finite.of_injective Twist.val fun _ _ => Twist.ext
  have hω := form_eq_one (S := twist h.form) (isPGroup_twist h.isPGroup h.form)
    (center_eq_one (h.odd hp) h.form) (twistVal h.form) (twistVal_mul_left _) (twistVal_mul_right _)
    (twistVal_self _) (fun x a b => twistVal_lambda _ a b x) (fun x a b => by rw [hc])
    fun a b => by
      have h1 := twist_circ_comm h.form a b h.circ_comm
      rw [hc a b, left_eq_mul] at h1
      exact mul_inv_eq_one.mp (Subtype.ext h1)
  have hcomm : commutator B = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    refine fun a _ => Subgroup.mem_centralizer_iff.mpr fun b _ => ?_
    have h1 : (half ⁅b, a⁆)⁻¹ = 1 := congrArg (fun z => z.val.val) (hω ⟨b⟩ ⟨a⟩)
    have h2 := half_mul_half (h.odd hp) ⁅b, a⁆
    rw [inv_eq_one.mp h1, one_mul] at h2
    exact commutatorElement_eq_one_iff_mul_comm.mp h2.symm
  have h1 := h.card_commutator
  rw [hcomm, Subgroup.card_bot] at h1
  exact (Fact.out : p.Prime).one_lt.ne h1

/-- The new second group has exponent `p`. -/
theorem twist_circ_pow (hp : 3 < p) (a : CircElem (twist h.form)) : a ^ p = 1 := by
  let : CommGroup (Twist h.form) :=
    { (inferInstance : Group (Twist h.form)) with
      mul_comm := commForm_mul_comm h.comm_mem (h.odd hp) }
  exact circ_pow_eq_one hp ((card_twistElem _).trans h.card) h.twist_pow (twist h.form) a

theorem mk_mem_annihilator {z : B} (hz : z ∈ commutator B) :
    (⟨z⟩ : Twist h.form) ∈ (twist h.form).annihilator :=
  mem_annihilator_twist _ (h.commutator_le_annihilator hz) fun b => by
    change (half ⁅z, b⁆)⁻¹ = 1
    rw [commutatorElement_eq_one_iff_mul_comm.mpr
      (ann_mul_comm (h.commutator_le_annihilator hz) b).symm, half, one_pow, inv_one]

/-- The new second group is `M₁ × C_p`. -/
theorem nonempty_twist_circ_mulEquiv (hp : 3 < p) :
    Nonempty (CircElem (twist h.form) ≃* M1xCp p) := by
  let S' := twist h.form
  have hleft : ∀ z ∈ commutator B, ∀ x : Twist h.form, S'.circ ⟨z⟩ x = ⟨z⟩ * x := fun z hz x => by
    rw [circ_eq, (h.mk_mem_annihilator hz).2.1, MulAut.one_apply]
  have hright : ∀ z ∈ commutator B, ∀ x : Twist h.form, S'.circ x ⟨z⟩ = x * ⟨z⟩ := fun z hz x => by
    rw [circ_eq, (h.mk_mem_annihilator hz).2.2]
  have hval : ∀ z ∈ commutator B, ∀ x : Twist h.form, (⟨z⟩ * x).val = z * x.val := fun z hz x => by
    rw [Twist.val_mul, show h.form.toFun z x.val = 1 from ?_, mul_one]
    change (half ⁅z, x.val⁆)⁻¹ = 1
    rw [commutatorElement_eq_one_iff_mul_comm.mpr
      (ann_mul_comm (h.commutator_le_annihilator hz) x.val).symm, half, one_pow, inv_one]
  -- The commutator subgroup of `(B, ⊕)`, as a subgroup of the new second group.
  let T' : Subgroup (CircElem S') :=
    { carrier := {x | x.val.val ∈ commutator B}
      one_mem' := show S'.circOne.val ∈ commutator B by
        rw [S'.circOne_eq_one]; exact one_mem _
      mul_mem' := fun {x y} hx hy => by
        change (S'.circ x.val y.val).val ∈ commutator B
        rw [show S'.circ x.val y.val = x.val * y.val from hleft _ hx _]
        exact (hval _ hx _).symm ▸ mul_mem hx hy
      inv_mem' := fun {x} hx => by
        have h1 : x⁻¹ = ⟨⟨x.val.val⁻¹⟩⟩ := inv_eq_of_mul_eq_one_right <| CircElem.ext <| by
          change S'.circ x.val _ = S'.circOne
          rw [show S'.circ x.val _ = x.val * _ from hleft _ hx _, S'.circOne_eq_one]
          exact Twist.ext ((hval _ hx _).trans (mul_inv_cancel _))
        rw [h1]
        exact (commutator B).inv_mem hx }
  have hT' : Nat.card T' = p := (Nat.card_congr ⟨fun x => ⟨x.val.val.val, x.2⟩,
    fun z => ⟨⟨⟨z.val⟩⟩, z.2⟩, fun _ => rfl, fun _ => rfl⟩).trans h.card_commutator
  refine nonempty_mulEquiv_M1xCp ((card_circElem _).trans ((card_twistElem _).trans h.card))
    (h.twist_circ_pow hp) (fun hc => h.twist_circ_not_comm hp fun a b =>
      congrArg CircElem.val (hc ⟨a⟩ ⟨b⟩)) T' hT' (fun z hz => ?_) fun a b => ?_
  · refine Subgroup.mem_center_iff.mpr fun x => CircElem.ext ?_
    change S'.circ x.val z.val = S'.circ z.val x.val
    rw [hleft _ hz, hright _ hz, ann_mul_comm (h.mk_mem_annihilator hz)]
  · have hform : ∀ u v, (h.form.toFun u v) ∈ commutator B := fun u v =>
      inv_mem (pow_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)) _)
    let z := (twistComm h.form a.val b.val).val.val
    have hz : z ∈ commutator B := by
      have h1 : (twistVal h.form b.val (S'.lambdaFun b.val a.val)).val⁻¹ =
          ⟨(h.form.toFun b.val.val (S'.lambdaFun b.val a.val).val)⁻¹⟩ := rfl
      change (⟨h.form.toFun a.val.val (S'.lambdaFun a.val b.val).val⟩ *
        (twistVal h.form b.val (S'.lambdaFun b.val a.val)).val⁻¹ : Twist h.form).val ∈ _
      rw [h1, hval _ (hform _ _)]
      exact mul_mem (hform _ _) (inv_mem (hform _ _))
    have hab : a * b = ⟨⟨z⟩⟩ * (b * a) := CircElem.ext <| by
      change S'.circ a.val b.val = S'.circ ⟨z⟩ (S'.circ b.val a.val)
      rw [twist_circ_comm h.form a.val b.val h.circ_comm, hleft _ hz,
        ← ann_mul_comm (h.mk_mem_annihilator hz)]
    have : ⁅a, b⁆ = ⟨⟨z⟩⟩ := by
      rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, hab, mul_inv_cancel_right]
    rw [this]; exact hz

end IsAbelianOverM1xCp

/-- **`Aut(B') = Aut(B)`**, in the form used on isomorphism classes: a bijection is an isomorphism of these skew
braces if and only if it is one of the new skew braces. -/
theorem IsAbelianOverM1xCp.isBraceMap_iff (hp : 3 < p) (hS : IsAbelianOverM1xCp p S)
    (hT : IsAbelianOverM1xCp p T) (f : B ≃ C) :
    IsBraceMap S T f ↔ IsBraceMap (twist hS.form) (twist hT.form) (fun u => ⟨f u.val⟩) := by
  have := hS.finite
  exact ⟨isBraceMap_commForm hS.comm_mem hT.comm_mem f,
    isBraceMap_of_twist hS.isPGroup (hS.odd hp) hS.circ_comm hT.circ_comm _ _ f⟩

end SkewBraces.SkewBrace
