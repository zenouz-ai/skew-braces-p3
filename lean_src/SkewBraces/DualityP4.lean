import SkewBraces.RecognitionP4
import SkewBraces.TwistDual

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
  intro z hz
  refine mem_annihilator_of_central (h.commutator_le hz) (lambdaFun_eq_self_of_card h.isPGroup _ h.card_commutator
    (fun x t ht => ?_) hz) (h.circ_comm z)
  have := Subgroup.mem_map_of_mem (S.lambdaAut x).toMonoidHom ht
  rwa [Subgroup.characteristic_iff_map_eq.mp inferInstance (S.lambdaAut x)] at this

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

theorem oneComm : S.OneComm := by
  refine ⟨fun hc => ?_, fun hc => (hc (circ_comm_iff.mpr h.circ_comm)).elim⟩
  have h1 : commutator B = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact fun a _ => Subgroup.mem_centralizer_iff.mpr fun b _ => hc b a
  have h2 := h.card_commutator
  rw [h1, Subgroup.card_bot] at h2
  exact ((Fact.out : p.Prime).one_lt.ne h2).elim

theorem isDual (hp : 3 < p) : h.form.IsDual :=
  commForm_isDual h.comm_mem (h.odd hp) (circ_comm_iff.mpr h.circ_comm)

/-- The new second group has exponent `p`. -/
theorem twist_circ_pow (hp : 3 < p) (a : CircElem (twist h.form)) : a ^ p = 1 := by
  let : CommGroup (Twist h.form) :=
    { (inferInstance : Group (Twist h.form)) with
      mul_comm := commForm_mul_comm h.comm_mem (h.odd hp) }
  exact circ_pow_eq_one hp ((card_twistElem _).trans h.card) h.twist_pow (twist h.form) a

theorem form_eq_one {z : B} (hz : z ∈ commutator B) (b : B) : h.form.toFun z b = 1 := by
  change (half ⁅z, b⁆)⁻¹ = 1
  rw [commutatorElement_eq_one_iff_mul_comm.mpr
    (ann_mul_comm (h.commutator_le_annihilator hz) b).symm, half, one_pow, inv_one]

/-- The new second group is `M₁ × C_p`: its commutators are in the commutator subgroup of `(B, ⊕)`. -/
theorem nonempty_twist_circ_mulEquiv (hp : 3 < p) :
    Nonempty (CircElem (twist h.form) ≃* M1xCp p) := by
  have := h.finite
  have h0 : ∀ z ∈ commutator B, ∀ b, h.form.toFun z b = 1 := fun _ hz => h.form_eq_one hz
  let T := twistSubgroup h.form (commutator B) h0
  have hT : T ≤ (twist h.form).annihilator := fun z hz =>
    mem_annihilator_twist _ (h.commutator_le_annihilator hz) (h.form_eq_one hz)
  have hnc := (h.isDual hp).comm_iff h.isPGroup (h.odd hp) h.oneComm
  refine nonempty_mulEquiv_M1xCp ((card_circElem _).trans ((card_twistElem _).trans h.card))
    (h.twist_circ_pow hp) (fun hc => hnc.2.mp hc (circ_comm_iff.mpr h.circ_comm)) (circSubgroup T hT)
    ((card_circSubgroup hT).trans ((card_twistSubgroup h0).trans h.card_commutator)) (circSubgroup_le_center hT)
    fun a b => circComm_twist_mem h.commutator_le_annihilator h0 (fun u v => ?_) (fun u v => ?_) a.val b.val
  · rw [circComm_eq_one (circ_comm_iff.mpr h.circ_comm)]
    exact one_mem _
  · exact inv_mem (pow_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)) _)

end IsAbelianOverM1xCp

/-- **`Aut(B') = Aut(B)`**, in the form used on isomorphism classes: a bijection is an isomorphism of these skew
braces if and only if it is one of the new skew braces. -/
theorem IsAbelianOverM1xCp.isBraceMap_iff (hp : 3 < p) (hS : IsAbelianOverM1xCp p S)
    (hT : IsAbelianOverM1xCp p T) (f : B ≃ C) :
    IsBraceMap S T f ↔ IsBraceMap (twist hS.form) (twist hT.form) (fun u => ⟨f u.val⟩) := by
  have := hS.finite
  exact (hS.isDual hp).isBraceMap_twist_iff hS.isPGroup (hS.odd hp) hS.oneComm hT.oneComm (hT.isDual hp) f

end SkewBraces.SkewBrace
