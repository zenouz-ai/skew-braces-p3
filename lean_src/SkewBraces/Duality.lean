import SkewBraces.Brace

/-!
# Duality of skew braces with `B / Ann(B)` an abelian trivial brace

The annihilator `Ann(B)` of a skew brace, the criterion for bi-skew braces (`isBiSkew_iff`), the exchange of the two
operations (`swap`) when `B / Ann(B)` is an abelian trivial brace, the twisting construction (`Twist`, `twist`), and the dual skew brace `B̂`
for finite skew braces of odd order: `B̂` is isomorphic to `(B, ⊙, ⊕)`, keeps the same `λ`-maps,
is an involution, and preserves skew brace isomorphisms and automorphisms.
-/

open scoped commutatorElement
noncomputable section
namespace SkewBraces
namespace SkewBrace
variable {B : Type*} [Group B] (S : SkewBrace B)

/-! ## Part 1. The annihilator -/
/-- `Ann(B)`: the `z` in the centre of `(B, ⊕)` with `λ_z = 1` and `λ_a z = z` for all `a`. -/
def annihilator : Subgroup B where
  carrier := {z | z ∈ Subgroup.center B ∧ S.lambdaAut z = 1 ∧ ∀ a, S.lambdaAut a z = z}
  one_mem' := ⟨one_mem _, by rw [← S.circOne_eq_one]; exact S.lambdaAut_circOne, fun a => map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx, lx, fx⟩ ⟨hy, ly, fy⟩
    refine ⟨mul_mem hx hy, ?_, fun a => by rw [map_mul, fx, fy]⟩
    have : S.circ x y = x * y := by
      have := congrArg (x * ·) (fy x); simpa [lambdaAut_apply] using this
    rw [← this, lambdaAut_circ, lx, ly, one_mul]
  inv_mem' := by
    rintro x ⟨hx, lx, fx⟩
    refine ⟨inv_mem hx, ?_, fun a => by rw [map_inv, fx]⟩
    have h : S.circ x x⁻¹ = S.circOne := by
      have := congrArg (x * ·) (congrArg (fun f : MulAut B => f x⁻¹) lx)
      simpa [lambdaAut_apply, circOne_eq_one] using this
    have := S.lambdaAut_circ x x⁻¹
    rw [h, lambdaAut_circOne, lx, one_mul] at this
    exact this.symm
/-- On `B / Ann(B)` the two operations agree and are commutative. -/
structure AbelianModAnn : Prop where
  comm : ∀ a b, a * b * (b * a)⁻¹ ∈ S.annihilator
  circ : ∀ a b, S.circ a b * (a * b)⁻¹ ∈ S.annihilator

/-! ## Part 2. Bi-skew braces (Childs, Caranti). No finiteness, no parity. -/
/-- `S` is bi-skew if `(B, ⊙, ⊕)` is a skew brace too. -/
def IsBiSkew : Prop := ∃ T : SkewBrace (CircElem S), ∀ a b : B, T.circ ⟨a⟩ ⟨b⟩ = ⟨a * b⟩

variable {S}
/-- The circle operation in terms of multiplication and `λ`. -/
theorem circ_eq (a b : B) : S.circ a b = a * S.lambdaAut a b := by simp [lambdaAut_apply]

/-- The condition of the criterion says that every `λ_a` is an automorphism of `(B, ⊙)`. -/
theorem lambdaAut_mul_iff : (∀ a b, S.lambdaAut (a * b) = S.lambdaAut b * S.lambdaAut a) ↔
    ∀ a b c, S.lambdaAut a (S.circ b c) = S.circ (S.lambdaAut a b) (S.lambdaAut a c) := by
  -- Both sides are `λ_a(b) ⊕ _`, with `λ_a λ_b (c)` on the left and `λ_{λ_a(b)} λ_a (c)` on the right.
  have key (a b c : B) : S.lambdaAut a (S.circ b c) = S.circ (S.lambdaAut a b) (S.lambdaAut a c) ↔
      S.lambdaAut (a * S.lambdaAut a b) c = (S.lambdaAut (S.lambdaAut a b) * S.lambdaAut a) c := by
    rw [circ_eq b, circ_eq (S.lambdaAut a b), map_mul, mul_right_inj, ← circ_eq a b, lambdaAut_circ]
    rfl
  refine ⟨fun h a b c => (key a b c).mpr (by rw [h]), fun h a b => MulEquiv.ext fun c => ?_⟩
  obtain ⟨b, rfl⟩ := (S.lambdaAut a).surjective b
  exact (key a b c).mp (h a b c)

/-- The skew brace `(B, ⊙, ⊕)`, if `λ_{a ⊕ b} = λ_b λ_a`. -/
def exchange (S : SkewBrace B) (h : ∀ a b, S.lambdaAut (a * b) = S.lambdaAut b * S.lambdaAut a) :
    SkewBrace (CircElem S) where
  circ a b := ⟨a.val * b.val⟩
  circOne := ⟨1⟩
  circInv a := ⟨a.val⁻¹⟩
  circ_assoc a b c := by simp [mul_assoc]
  one_circ a := by simp
  circ_one a := by simp
  inv_circ a := by simp
  brace a b c := by
    have key (x : B) : (⟨a.val * S.lambdaAut a.val x⟩ : CircElem S) = a * ⟨x⟩ := CircElem.ext (circ_eq _ _).symm
    obtain ⟨x, hx⟩ := (S.lambdaAut a.val).surjective b.val
    obtain ⟨y, hy⟩ := (S.lambdaAut a.val).surjective c.val
    have hxy : (b * c).val = S.lambdaAut a.val (S.circ x y) := by
      rw [CircElem.val_mul, lambdaAut_mul_iff.mp h, hx, hy]
    rw [hxy, ← hx, ← hy, key, key, key, mul_assoc, inv_mul_cancel_left, mul_assoc]
    rfl

/-- Lemma `lem:biskew`: `S` is bi-skew if and only if `λ_{a ⊕ b} = λ_b λ_a` for all `a`, `b`. -/
theorem isBiSkew_iff : S.IsBiSkew ↔ ∀ a b, S.lambdaAut (a * b) = S.lambdaAut b * S.lambdaAut a := by
  refine ⟨fun ⟨T, hT⟩ => lambdaAut_mul_iff.mpr fun a b c => ?_, fun h => ⟨S.exchange h, fun _ _ => rfl⟩⟩
  -- The `λ`-map of `T` at `a` is the inverse of `λ_a`.
  have hl (x : B) : T.lambdaAut ⟨a⟩ ⟨S.lambdaAut a x⟩ = ⟨x⟩ := by
    rw [lambdaAut_apply, lambdaFun_apply, hT, ← circ_eq]
    exact inv_mul_cancel_left (⟨a⟩ : CircElem S) ⟨x⟩
  have h : (⟨S.lambdaAut a (S.circ b c)⟩ : CircElem S) = ⟨S.lambdaAut a b⟩ * ⟨S.lambdaAut a c⟩ :=
    (T.lambdaAut ⟨a⟩).injective (by rw [map_mul, hl, hl, hl]; rfl)
  exact congrArg CircElem.val h

theorem lambdaAut_mul_ann {z : B} (hz : z ∈ S.annihilator) (x : B) :
    S.lambdaAut (x * z) = S.lambdaAut x := by
  have h : S.circ x z = x * z := by rw [circ_eq, hz.2.2]
  rw [← h, lambdaAut_circ, hz.2.1, mul_one]
private theorem lambdaAut_eq_of_div {x y : B} (h : x * y⁻¹ ∈ S.annihilator) :
    S.lambdaAut x = S.lambdaAut y := by
  have h1 : x = y * (x * y⁻¹) := by
    rw [Subgroup.mem_center_iff.mp h.1 y]; group
  rw [h1, lambdaAut_mul_ann h]
/-- If `B / Ann(B)` is an abelian trivial brace, then `(B, ⊙, ⊕)` is a skew brace too: the operations are exchanged. -/
def swap (S : SkewBrace B) (h : S.AbelianModAnn) : SkewBrace (CircElem S) :=
  S.exchange fun a b => by
    rw [lambdaAut_eq_of_div (h.comm a b), ← lambdaAut_eq_of_div (h.circ b a), lambdaAut_circ]

/-! ## Part 3. The twisting lemma (Lemma 1) -/
/-- A form `ω : B × B → Ann(B)` that is additive in each variable, alternating, `λ`-invariant, and trivial on its own values. -/
structure TwistForm (S : SkewBrace B) where
  toFun : B → B → B
  mem_annihilator : ∀ u v, toFun u v ∈ S.annihilator
  map_mul_left : ∀ u v w, toFun (u * v) w = toFun u w * toFun v w
  map_mul_right : ∀ u v w, toFun u (v * w) = toFun u v * toFun u w
  map_self : ∀ u, toFun u u = 1
  map_map : ∀ u v w, toFun (toFun u v) w = 1
  map_lambda : ∀ a u v, toFun (S.lambdaFun a u) (S.lambdaFun a v) = toFun u v

/-- Elements of the annihilator commute with every element of `B`. -/
theorem ann_mul_comm {z : B} (hz : z ∈ S.annihilator) (x : B) : x * z = z * x :=
  Subgroup.mem_center_iff.mp hz.1 x
private theorem ann_lambda_fix {z : B} (hz : z ∈ S.annihilator) (a : B) : S.lambdaFun a z = z := hz.2.2 a
/-- Rearranging a product when one factor lies in the annihilator. -/
theorem mul_ann_mul {a b c d : B} (hb : b ∈ S.annihilator) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc a, ← mul_assoc b, ← ann_mul_comm hb c, mul_assoc c, ← mul_assoc a]
private theorem TwistForm.map_one_left (ω : TwistForm S) (v : B) : ω.toFun 1 v = 1 :=
  mul_eq_left.mp (by have h := ω.map_mul_left 1 1 v; rwa [one_mul] at h : ω.toFun 1 v = _).symm
private theorem TwistForm.map_one_right (ω : TwistForm S) (u : B) : ω.toFun u 1 = 1 :=
  mul_eq_left.mp (by have h := ω.map_mul_right u 1 1; rwa [one_mul] at h : ω.toFun u 1 = _).symm
private theorem TwistForm.map_inv_left (ω : TwistForm S) (u v : B) : ω.toFun u⁻¹ v = (ω.toFun u v)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← ω.map_mul_left, inv_mul_cancel, ω.map_one_left]
private theorem TwistForm.map_inv_right (ω : TwistForm S) (u v : B) : ω.toFun u v⁻¹ = (ω.toFun u v)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← ω.map_mul_right, inv_mul_cancel, ω.map_one_right]
/-- A twist form is antisymmetric: `ω(u, v) = ω(v, u)⁻¹`. -/
theorem TwistForm.antisymm (ω : TwistForm S) (u v : B) : ω.toFun u v = (ω.toFun v u)⁻¹ := by
  have h := ω.map_self (u * v)
  rw [ω.map_mul_left, ω.map_mul_right, ω.map_mul_right, ω.map_self, ω.map_self, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The set `B` with the twisted sum `u ⊕ v ⊕ ω(u, v)`. -/
@[ext] structure Twist (ω : TwistForm S) where
  val : B

variable (ω : TwistForm S)
instance : Mul (Twist ω) := ⟨fun u v => ⟨u.val * v.val * ω.toFun u.val v.val⟩⟩
instance : One (Twist ω) := ⟨⟨1⟩⟩
instance : Inv (Twist ω) := ⟨fun u => ⟨u.val⁻¹⟩⟩
/-- Multiplication in `Twist ω` is `u * v * ω(u, v)`. -/
@[simp] theorem Twist.val_mul (u v : Twist ω) : (u * v).val = u.val * v.val * ω.toFun u.val v.val := rfl
/-- The twisted sum is a group law. -/
instance : Group (Twist ω) := Group.ofLeftAxioms
  (fun u v w => by
    ext; simp only [Twist.val_mul, ω.map_mul_left, ω.map_mul_right, ω.map_map, mul_one]
    rw [ω.antisymm u.val (ω.toFun v.val w.val), ω.map_map, inv_one, mul_one,
      mul_assoc (u.val * v.val), ← ann_mul_comm (ω.mem_annihilator u.val v.val) w.val,
      ← mul_assoc (u.val * v.val), mul_assoc (u.val * v.val * w.val), ← mul_assoc (ω.toFun u.val v.val),
      ann_mul_comm (ω.mem_annihilator v.val w.val) (ω.toFun u.val v.val * ω.toFun u.val w.val),
      ← mul_assoc (u.val * v.val * w.val), mul_assoc u.val, mul_assoc u.val])
  (fun u => by ext; change 1 * u.val * ω.toFun 1 u.val = u.val; simp [ω.map_one_left])
  (fun u => by ext; change u.val⁻¹ * u.val * ω.toFun u.val⁻¹ u.val = 1; simp [ω.map_inv_left, ω.map_self])

/-- Powers in `Twist ω` agree with powers in `B`. -/
theorem twist_pow_val (x : Twist ω) (n : ℕ) : (x ^ n).val = x.val ^ n := by
  have hω : ∀ k, ω.toFun (x.val ^ k) x.val = 1 := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact ω.map_one_left x.val
    | succ k ih => rw [pow_succ, ω.map_mul_left, ih, ω.map_self, one_mul]
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, Twist.val_mul, ih, hω, mul_one, pow_succ]

private theorem twist_lambda_mul (a : B) (x y : Twist ω) :
    (⟨S.lambdaFun a (x * y).val⟩ : Twist ω) = ⟨S.lambdaFun a x.val⟩ * ⟨S.lambdaFun a y.val⟩ := Twist.ext <| by
  simp only [Twist.val_mul, S.lambdaFun_mul]; rw [ann_lambda_fix (ω.mem_annihilator x.val y.val), ω.map_lambda]

/-- **Lemma 1.** With the twisted sum and the same maps `λ_u`, `B` is a skew brace: `u ⊙' v = u ⊕' λ_u v`. -/
def twist : SkewBrace (Twist ω) where
  circ u v := u * ⟨S.lambdaFun u.val v.val⟩
  circOne := 1
  circInv u := ⟨S.circInv u.val⟩
  circ_assoc u v w := by
    have hlam : S.lambdaFun (u * ⟨S.lambdaFun u.val v.val⟩).val w.val = S.lambdaFun u.val (S.lambdaFun v.val w.val) := by
      rw [show (u * ⟨S.lambdaFun u.val v.val⟩).val = S.circ u.val v.val * ω.toFun u.val (S.lambdaFun u.val v.val) by
          rw [Twist.val_mul, ← S.lambdaAut_apply, ← circ_eq],
        ← S.lambdaAut_apply, lambdaAut_mul_ann (ω.mem_annihilator _ _), S.lambdaAut_apply, ← S.lambdaFun_comp]
    rw [hlam, mul_assoc, ← twist_lambda_mul]
  one_circ u := by
    change (1 : Twist ω) * ⟨S.lambdaFun 1 u.val⟩ = u; rw [one_mul, show S.lambdaFun 1 u.val = u.val by simp [S.one_circ_add]]
  circ_one u := by
    change u * ⟨S.lambdaFun u.val 1⟩ = u; rw [show (⟨S.lambdaFun u.val 1⟩ : Twist ω) = 1 from Twist.ext (S.lambdaFun_one u.val), mul_one]
  inv_circ u := by
    ext; change S.circInv u.val * S.lambdaFun (S.circInv u.val) u.val * ω.toFun (S.circInv u.val) (S.lambdaFun (S.circInv u.val) u.val) = 1
    rw [show S.lambdaFun (S.circInv u.val) u.val = (S.circInv u.val)⁻¹ by simp [S.inv_circ, S.circOne_eq_one],
      mul_inv_cancel, one_mul, ω.map_inv_right, ω.map_self, inv_one]
  brace u v w := by
    change u * ⟨S.lambdaFun u.val (v * w).val⟩ = (u * ⟨S.lambdaFun u.val v.val⟩) * u⁻¹ * (u * ⟨S.lambdaFun u.val w.val⟩)
    rw [twist_lambda_mul]; group

/-- The twist keeps the `λ`-map. -/
theorem lambdaFun_twist (u v : Twist ω) : ((twist ω).lambdaFun u v).val = S.lambdaFun u.val v.val := by
  change (u⁻¹ * (u * ⟨S.lambdaFun u.val v.val⟩)).val = S.lambdaFun u.val v.val; rw [inv_mul_cancel_left]

/-! ## Part 4. The dual skew brace (Theorem 2) -/
/-- For odd `|B|`, the square root of `z`. -/
def half (z : B) : B := z ^ ((Nat.card B + 1) / 2)
private theorem pow_card_succ_self (hodd : Odd (Nat.card B)) (z : B) :
    z ^ ((Nat.card B + 1) / 2 + (Nat.card B + 1) / 2) = z := by
  obtain ⟨k, hk⟩ := hodd; have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  rw [show (Nat.card B + 1) / 2 + (Nat.card B + 1) / 2 = Nat.card B + 1 by omega,
    pow_succ, pow_card_eq_one', one_mul]
/-- Squaring `half z` recovers `z` when `|B|` is odd. -/
theorem half_mul_half (hodd : Odd (Nat.card B)) (z : B) : half z * half z = z := by rw [half, ← pow_add, pow_card_succ_self hodd]
/-- In a finite group of odd order, elements with the same square are equal. -/
theorem eq_of_sq_eq (hodd : Odd (Nat.card B)) {x y : B} (h : x * x = y * y) : x = y := by
  rw [← pow_card_succ_self hodd x, ← two_mul, pow_mul, sq, h, ← sq, ← pow_mul, two_mul, pow_card_succ_self hodd]
/-- `half` preserves the annihilator. -/
theorem half_mem_ann {z : B} (hz : z ∈ S.annihilator) : half z ∈ S.annihilator := pow_mem hz _

/-- The commutator `k(u, v)` of `(B, ⊙)`, as an element of `B`. The commutator `c(u, v)` of `(B, ⊕)` is `⁅u, v⁆`. -/
def circComm (S : SkewBrace B) (u v : B) : B := (⁅(⟨u⟩ : CircElem S), ⟨v⟩⁆ : CircElem S).val

private def D (S : SkewBrace B) (u v : B) : B := S.lambdaFun u v * v⁻¹
private theorem D_mem_ann (h : S.AbelianModAnn) (u v : B) : D S u v ∈ S.annihilator := by
  have h1 := h.circ u v
  rw [show D S u v = u⁻¹ * (S.circ u v * (u * v)⁻¹) * u by simp [D, mul_assoc], mul_assoc, ← ann_mul_comm h1 u,
    inv_mul_cancel_left]
  exact h1
private theorem lambdaFun_eq_mul_D (h : S.AbelianModAnn) (u v : B) : S.lambdaFun u v = v * D S u v := by
  rw [ann_mul_comm (D_mem_ann h u v), D, inv_mul_cancel_right]
private theorem circ_eq_mul_D (h : S.AbelianModAnn) (u v : B) : S.circ u v = u * v * D S u v := by
  rw [circ_eq, S.lambdaAut_apply, lambdaFun_eq_mul_D h, mul_assoc]
private theorem D_mul_right (h : S.AbelianModAnn) (u v w : B) : D S u (v * w) = D S u v * D S u w := by
  rw [D, S.lambdaFun_mul, mul_inv_rev, mul_assoc (S.lambdaFun u v), ← mul_assoc (S.lambdaFun u w)]
  change S.lambdaFun u v * (D S u w * v⁻¹) = D S u v * D S u w
  rw [← ann_mul_comm (D_mem_ann h u w) v⁻¹, ← mul_assoc]; rfl
private theorem D_mul_left (h : S.AbelianModAnn) (u v w : B) : D S (u * v) w = D S u w * D S v w := by
  have hlam : S.lambdaFun (u * v) w = S.lambdaFun u (S.lambdaFun v w) := by
    rw [← S.lambdaAut_apply, ← lambdaAut_eq_of_div (h.circ u v), lambdaAut_circ]; rfl
  rw [D, hlam, lambdaFun_eq_mul_D h v w, S.lambdaFun_mul, ann_lambda_fix (D_mem_ann h v w),
    mul_assoc, ← ann_mul_comm (D_mem_ann h v w) w⁻¹, ← mul_assoc]; rfl
private theorem D_ann_left {z : B} (hz : z ∈ S.annihilator) (v : B) : D S z v = 1 := by rw [D, ← S.lambdaAut_apply, hz.2.1]; exact mul_inv_cancel v
private theorem D_ann_right {z : B} (hz : z ∈ S.annihilator) (u : B) : D S u z = 1 := by rw [D, ann_lambda_fix hz, mul_inv_cancel]
private theorem D_mul_ann_left (h : S.AbelianModAnn) {z : B} (hz : z ∈ S.annihilator) (u v : B) : D S (u * z) v = D S u v := by rw [D_mul_left h, D_ann_left hz, mul_one]
private theorem D_mul_ann_right (h : S.AbelianModAnn) {z : B} (hz : z ∈ S.annihilator) (u v : B) : D S u (v * z) = D S u v := by rw [D_mul_right h, D_ann_right hz, mul_one]
private theorem D_inv_left (h : S.AbelianModAnn) (u v : B) : D S u⁻¹ v = (D S u v)⁻¹ := eq_inv_of_mul_eq_one_left <| by rw [← D_mul_left h, inv_mul_cancel, D_ann_left (one_mem _)]
private theorem D_inv_right (h : S.AbelianModAnn) (u v : B) : D S u v⁻¹ = (D S u v)⁻¹ := eq_inv_of_mul_eq_one_left <| by rw [← D_mul_right h, inv_mul_cancel, D_ann_right (one_mem _)]
private theorem D_lambda (h : S.AbelianModAnn) (a u v : B) : D S (S.lambdaFun a u) (S.lambdaFun a v) = D S u v := by
  rw [lambdaFun_eq_mul_D h a u, lambdaFun_eq_mul_D h a v, D_mul_ann_left h (D_mem_ann h a u), D_mul_ann_right h (D_mem_ann h a v)]

private theorem comm_mem_ann (h : S.AbelianModAnn) (u v : B) : ⁅u, v⁆ ∈ S.annihilator := by simpa [commutatorElement_def, mul_assoc] using h.comm u v
private theorem comm_mul_left (h : S.AbelianModAnn) (u v w : B) : ⁅u * v, w⁆ = ⁅u, w⁆ * ⁅v, w⁆ := by
  rw [show ⁅u * v, w⁆ = u * (⁅v, w⁆ * (w * u⁻¹ * w⁻¹)) by simp [commutatorElement_def, mul_assoc],
    ← ann_mul_comm (comm_mem_ann h v w)]; simp [commutatorElement_def, mul_assoc]
private theorem comm_mul_right (h : S.AbelianModAnn) (u v w : B) : ⁅u, v * w⁆ = ⁅u, v⁆ * ⁅u, w⁆ := by
  rw [show ⁅u, v * w⁆ = ⁅u, v⁆ * (v * ⁅u, w⁆ * v⁻¹) by simp [commutatorElement_def, mul_assoc],
    ann_mul_comm (comm_mem_ann h u w)]; simp [mul_assoc]
private theorem comm_ann_left {z : B} (hz : z ∈ S.annihilator) (v : B) : ⁅z, v⁆ = 1 := by rw [commutatorElement_def, ← ann_mul_comm hz]; group
private theorem comm_lambda (h : S.AbelianModAnn) (a u v : B) : ⁅S.lambdaFun a u, S.lambdaFun a v⁆ = ⁅u, v⁆ := by
  rw [← S.lambdaAut_apply, ← S.lambdaAut_apply, ← map_commutatorElement, S.lambdaAut_apply, ann_lambda_fix (comm_mem_ann h u v)]

private theorem circComm_eq (h : S.AbelianModAnn) (u v : B) :
    S.circComm u v = ⁅u, v⁆ * D S u v * (D S v u)⁻¹ := by
  set z := ⁅u, v⁆ * D S u v * (D S v u)⁻¹
  have hz : z ∈ S.annihilator :=
    mul_mem (mul_mem (comm_mem_ann h u v) (D_mem_ann h u v)) (inv_mem (D_mem_ann h v u))
  have hcz : (⟨z⟩ : CircElem S) * (⟨v⟩ * ⟨u⟩) = ⟨u⟩ * ⟨v⟩ := by
    apply CircElem.ext; change S.circ z (S.circ v u) = S.circ u v
    rw [circ_eq, hz.2.1, MulAut.one_apply, circ_eq_mul_D h v u, circ_eq_mul_D h u v,
      show z * (v * u * D S v u) = (⁅u, v⁆ * (D S u v * (D S v u)⁻¹)) * ((v * u) * D S v u) by simp [z, mul_assoc],
      mul_ann_mul (mul_mem (D_mem_ann h u v) (inv_mem (D_mem_ann h v u)))]
    simp [commutatorElement_def, mul_assoc]
  exact (congrArg CircElem.val (mul_right_cancel (b := ⟨v⟩ * ⟨u⟩) (by rw [hcz, commutatorElement_def]; group))).symm
private theorem circComm_mem_ann (h : S.AbelianModAnn) (u v : B) : S.circComm u v ∈ S.annihilator := by
  rw [circComm_eq h]; exact mul_mem (mul_mem (comm_mem_ann h u v) (D_mem_ann h u v)) (inv_mem (D_mem_ann h v u))
private theorem circComm_mul_left (h : S.AbelianModAnn) (u v w : B) :
    S.circComm (u * v) w = S.circComm u w * S.circComm v w := by
  rw [circComm_eq h, circComm_eq h, circComm_eq h, comm_mul_left h, D_mul_left h, D_mul_right h,
    mul_inv_rev, ann_mul_comm (inv_mem (D_mem_ann h w u)), mul_ann_mul (comm_mem_ann h v w),
    mul_ann_mul (mul_mem (comm_mem_ann h v w) (D_mem_ann h v w))]
private theorem circComm_mul_right (h : S.AbelianModAnn) (u v w : B) :
    S.circComm u (v * w) = S.circComm u v * S.circComm u w := by
  rw [circComm_eq h, circComm_eq h, circComm_eq h, comm_mul_right h, D_mul_right h, D_mul_left h,
    mul_inv_rev, ann_mul_comm (inv_mem (D_mem_ann h v u)), mul_ann_mul (comm_mem_ann h u w),
    mul_ann_mul (mul_mem (comm_mem_ann h u w) (D_mem_ann h u w))]
private theorem circComm_ann_left (h : S.AbelianModAnn) {z : B} (hz : z ∈ S.annihilator) (v : B) : S.circComm z v = 1 := by
  rw [circComm_eq h, comm_ann_left hz, D_ann_left hz, D_ann_right hz]; simp
private theorem circComm_lambda (h : S.AbelianModAnn) (a u v : B) : S.circComm (S.lambdaFun a u) (S.lambdaFun a v) = S.circComm u v := by
  rw [circComm_eq h, circComm_eq h, comm_lambda h, D_lambda h, D_lambda h]

/-- `z ↦ (half z)⁻¹` is multiplicative on the annihilator. -/
theorem half_inv_mul {x y : B} (hx : x ∈ S.annihilator) (hy : y ∈ S.annihilator) :
    (half (x * y))⁻¹ = (half x)⁻¹ * (half y)⁻¹ := by
  rw [half, Commute.mul_pow (ann_mul_comm hy x), mul_inv_rev, ← half, ← half, ann_mul_comm (inv_mem (half_mem_ann hx))]

/-- The form `ω = -½(c + k)`. -/
def dualForm (S : SkewBrace B) (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) : TwistForm S where
  toFun u v := (half (⁅u, v⁆ * S.circComm u v))⁻¹
  mem_annihilator u v := inv_mem (pow_mem (mul_mem (comm_mem_ann h u v) (circComm_mem_ann h u v)) _)
  map_mul_left u v w := by
    rw [comm_mul_left h, circComm_mul_left h, mul_ann_mul (comm_mem_ann h v w),
      half_inv_mul (mul_mem (comm_mem_ann h u w) (circComm_mem_ann h u w)) (mul_mem (comm_mem_ann h v w) (circComm_mem_ann h v w))]
  map_mul_right u v w := by
    rw [comm_mul_right h, circComm_mul_right h, mul_ann_mul (comm_mem_ann h u w),
      half_inv_mul (mul_mem (comm_mem_ann h u v) (circComm_mem_ann h u v)) (mul_mem (comm_mem_ann h u w) (circComm_mem_ann h u w))]
  map_self u := by have _ := hodd; simp [commutatorElement_self, circComm, S.circOne_eq_one, half]
  map_map u v w := by
    have hz : (half (⁅u, v⁆ * S.circComm u v))⁻¹ ∈ S.annihilator :=
      inv_mem (pow_mem (mul_mem (comm_mem_ann h u v) (circComm_mem_ann h u v)) _)
    rw [comm_ann_left hz, circComm_ann_left h hz, mul_one, half, one_pow, inv_one]
  map_lambda a u v := by rw [comm_lambda h, circComm_lambda h]

/-- The set `B` with the sum `u ⊕ v ⊖ ½(c(u, v) ⊕ k(u, v))`. -/
abbrev Dual (S : SkewBrace B) (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) := Twist (dualForm S h hodd)
/-- The dual skew brace `B̂`. -/
abbrev dual (S : SkewBrace B) (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) : SkewBrace (Dual S h hodd) :=
  twist (dualForm S h hodd)

private theorem dualForm_ann_left (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) {z : B} (hz : z ∈ S.annihilator) (v : B) :
    (dualForm S h hodd).toFun z v = 1 := by
  change (half (⁅z, v⁆ * S.circComm z v))⁻¹ = 1; rw [comm_ann_left hz, circComm_ann_left h hz, mul_one, half, one_pow, inv_one]
private theorem dualForm_ann_right (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) {z : B} (hz : z ∈ S.annihilator) (u : B) :
    (dualForm S h hodd).toFun u z = 1 := by rw [(dualForm S h hodd).antisymm, dualForm_ann_left h hodd hz, inv_one]
private theorem dualForm_sq (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) (u v : B) :
    (dualForm S h hodd).toFun u v * (dualForm S h hodd).toFun u v = (⁅u, v⁆ * S.circComm u v)⁻¹ := by
  change (half _)⁻¹ * (half _)⁻¹ = _; rw [← mul_inv_rev, half_mul_half hodd]
private theorem mem_dual_ann (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) {z : B} (hz : z ∈ S.annihilator) :
    (⟨z⟩ : Dual S h hodd) ∈ (dual S h hodd).annihilator :=
  ⟨Subgroup.mem_center_iff.mpr fun x => Twist.ext <| by
      rw [Twist.val_mul, Twist.val_mul, dualForm_ann_left h hodd hz, dualForm_ann_right h hodd hz, mul_one, mul_one, ann_mul_comm hz],
    MulEquiv.ext fun x => Twist.ext <| by rw [lambdaAut_apply, lambdaFun_twist, ← S.lambdaAut_apply, hz.2.1]; rfl,
    fun a => Twist.ext <| by rw [lambdaAut_apply, lambdaFun_twist, ann_lambda_fix hz]⟩
private theorem dual_comm_eq (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) (u v : Dual S h hodd) :
    ⁅u, v⁆ = ⟨(S.circComm u.val v.val)⁻¹⟩ := by
  set ω := dualForm S h hodd
  have hk : (S.circComm u.val v.val)⁻¹ = ⁅u.val, v.val⁆ * (ω.toFun u.val v.val * ω.toFun u.val v.val) := by
    rw [dualForm_sq h hodd, mul_inv_rev, ann_mul_comm (inv_mem (comm_mem_ann h u.val v.val)),
      ← mul_assoc, mul_inv_cancel, one_mul]
  have hmul : (⟨(S.circComm u.val v.val)⁻¹⟩ : Dual S h hodd) * (v * u) = u * v := by
    apply Twist.ext; rw [Twist.val_mul, Twist.val_mul, Twist.val_mul,
      dualForm_ann_left h hodd (inv_mem (circComm_mem_ann h u.val v.val)), mul_one,
      ω.antisymm v.val u.val, hk, mul_ann_mul (mul_mem (ω.mem_annihilator _ _) (ω.mem_annihilator _ _))]
    simp [ω, commutatorElement_def, mul_assoc]
  exact (mul_right_cancel (b := v * u) (by rw [hmul, commutatorElement_def]; group)).symm

variable [Finite B]
instance (h : S.AbelianModAnn) (hodd : Odd (Nat.card B)) : Finite (Dual S h hodd) :=
  Finite.of_injective Twist.val fun _ _ => Twist.ext

variable (h : S.AbelianModAnn) (hodd : Odd (Nat.card B))
/-- **`B̂` is isomorphic to `B` with its operations exchanged**, by `u ↦ ⊖u ⊕ ½ D(u, u)`, where `D(u, v) = λ_u v ⊖ v`. -/
theorem exists_braceIso_swap_dual : ∃ e : BraceIso (swap S h) (dual S h hodd),
    ∀ u, e.toFun u = ⟨u.val⁻¹ * half (S.lambdaFun u.val u.val * u.val⁻¹)⟩ := by
  have _ := ‹Finite B›; let φ : B → B := fun u => u⁻¹ * half (D S u u)
  have hφ_ann : ∀ u, half (D S u u) ∈ S.annihilator := fun u => half_mem_ann (D_mem_ann h u u)
  have hDφ : ∀ u v, D S (φ u) (φ v) = D S u v := fun u v => by
    simp only [φ]; rw [D_mul_ann_left h (hφ_ann u), D_mul_ann_right h (hφ_ann v), D_inv_left h, D_inv_right h, inv_inv]
  have hφ_invol : ∀ u, φ (φ u) = u := fun u => by
    simp only [φ, hDφ u u, mul_inv_rev, inv_inv]; rw [mul_assoc, ann_mul_comm (hφ_ann u) u, inv_mul_cancel_left]
  have hφ_mul_ann : ∀ {z : B}, z ∈ S.annihilator → ∀ u, φ (u * z) = φ u * z⁻¹ := fun hz u => by
    simp only [φ, D_mul_ann_left h hz, D_mul_ann_right h hz, mul_inv_rev]; rw [mul_assoc, ← ann_mul_comm (inv_mem hz)]
  have hωφ : ∀ u v, (dualForm S h hodd).toFun (φ u) (φ v) = (dualForm S h hodd).toFun u v := fun u v => by
    simp only [φ]; rw [(dualForm S h hodd).map_mul_left, dualForm_ann_left h hodd (hφ_ann u), mul_one,
      (dualForm S h hodd).map_mul_right, dualForm_ann_right h hodd (hφ_ann v), mul_one,
      (dualForm S h hodd).map_inv_left, (dualForm S h hodd).map_inv_right, inv_inv]
  have hφ_circ : ∀ u v, (⟨φ (S.circ u v)⟩ : Dual S h hodd) = ⟨φ u⟩ * ⟨φ v⟩ := fun u v => by
    apply Twist.ext; rw [Twist.val_mul, hωφ, circ_eq_mul_D h, hφ_mul_ann (D_mem_ann h u v)]
    simp only [φ, mul_inv_rev]
    have hR : u⁻¹ * half (D S u u) * (v⁻¹ * half (D S v v)) * (dualForm S h hodd).toFun u v =
        v⁻¹ * u⁻¹ * (half (D S u u) * half (D S v v) * (⁅u, v⁆ * (dualForm S h hodd).toFun u v)) := by
      rw [mul_ann_mul (hφ_ann u), show v⁻¹ * u⁻¹ = u⁻¹ * v⁻¹ * ⁅u, v⁆⁻¹ by simp [commutatorElement_def, mul_assoc],
        mul_assoc (u⁻¹ * v⁻¹), mul_assoc (u⁻¹ * v⁻¹), ← mul_assoc ⁅u, v⁆⁻¹,
        ← ann_mul_comm (inv_mem (comm_mem_ann h u v)), mul_assoc (half (D S u u) * half (D S v v)),
        ← mul_assoc ⁅u, v⁆⁻¹, inv_mul_cancel, one_mul]
    rw [mul_assoc (v⁻¹ * u⁻¹), hR]; congr 1; refine eq_of_sq_eq hodd ?_
    trans D S u u * D S v v * ((D S u v)⁻¹ * D S v u)
    · rw [mul_ann_mul (inv_mem (D_mem_ann h u v)), half_mul_half hodd, D_mul_left h, D_mul_right h, D_mul_right h,
        ann_mul_comm (D_mem_ann h v v) (D S v u), mul_ann_mul (D_mem_ann h u v), mul_assoc (D S u u * D S v v),
        mul_ann_mul (D_mem_ann h v u), ann_mul_comm (inv_mem (D_mem_ann h u v)) (D S u v),
        inv_mul_cancel, one_mul, ann_mul_comm (inv_mem (D_mem_ann h u v)) (D S v u)]
    · symm
      rw [mul_ann_mul (mul_mem (comm_mem_ann h u v) ((dualForm S h hodd).mem_annihilator u v)),
        mul_ann_mul (hφ_ann v), half_mul_half hodd, half_mul_half hodd,
        mul_ann_mul ((dualForm S h hodd).mem_annihilator u v), dualForm_sq h hodd,
        circComm_eq h, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv,
        ann_mul_comm (inv_mem (comm_mem_ann h u v)), ← mul_assoc (⁅u, v⁆ * ⁅u, v⁆),
        mul_assoc ⁅u, v⁆, mul_inv_cancel, mul_one, ← mul_assoc (D S v u),
        ann_mul_comm (inv_mem (comm_mem_ann h u v)), ← mul_assoc ⁅u, v⁆, mul_inv_cancel,
        one_mul, ann_mul_comm (inv_mem (D_mem_ann h u v)) (D S v u)]
  refine ⟨⟨⟨fun u => ⟨φ u.val⟩, fun a b => hφ_circ a.val b.val, fun a b => ?_⟩,
    fun v => ⟨φ v.val⟩, fun a => CircElem.ext (hφ_invol a.val), fun v => Twist.ext (hφ_invol v.val)⟩, fun _ => rfl⟩
  have hmul_ann : ∀ (x : Dual S h hodd) {z : B}, z ∈ S.annihilator → x * ⟨z⟩ = ⟨x.val * z⟩ :=
    fun x {z} hz => Twist.ext <| by rw [Twist.val_mul, dualForm_ann_right h hodd hz, mul_one]
  change (⟨φ (a.val * b.val)⟩ : Dual S h hodd) = ⟨φ a.val⟩ * ⟨S.lambdaFun (φ a.val) (φ b.val)⟩
  rw [show a.val * b.val = S.circ a.val b.val * (D S a.val b.val)⁻¹ by rw [circ_eq_mul_D h, mul_inv_cancel_right],
    hφ_mul_ann (inv_mem (D_mem_ann h a.val b.val)), inv_inv, ← hmul_ann _ (D_mem_ann h a.val b.val),
    hφ_circ, mul_assoc, hmul_ann _ (D_mem_ann h a.val b.val), ← hDφ a.val b.val, ← lambdaFun_eq_mul_D h]

/-- **Theorem 2, first isomorphism:** `(B̂, ⊕) ≅ (B, ⊙)`. -/
theorem dual_add_iso : Nonempty (Dual S h hodd ≃* CircElem S) := by
  obtain ⟨e, _⟩ := exists_braceIso_swap_dual h hodd
  exact ⟨(MulEquiv.mk ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩ e.map_mul').symm⟩

/-- **Theorem 2, second isomorphism:** `(B̂, ⊙) ≅ (B, ⊕)`. -/
theorem dual_circ_iso : Nonempty (CircElem (dual S h hodd) ≃* B) := by
  obtain ⟨e, _⟩ := exists_braceIso_swap_dual h hodd
  exact ⟨(MulEquiv.mk ⟨fun a => ⟨e.toFun ⟨a⟩⟩, fun c => (e.invFun c.val).val,
    fun a => congrArg CircElem.val (e.left_inv ⟨a⟩), fun c => CircElem.ext (e.right_inv c.val)⟩
    (fun a b => CircElem.ext (e.map_circ' ⟨a⟩ ⟨b⟩))).symm⟩

/-- The dual satisfies the hypothesis again. -/
theorem dual_abelianModAnn : (dual S h hodd).AbelianModAnn := by
  have _ := ‹Finite B›; refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [show a * b * (b * a)⁻¹ = ⁅a, b⁆ by simp [commutatorElement_def, mul_assoc], dual_comm_eq h hodd]
    exact mem_dual_ann h hodd (inv_mem (circComm_mem_ann h a.val b.val))
  · have hcirc : (dual S h hodd).circ a b = (a * b) * ⟨D S a.val b.val⟩ := by
      change a * ⟨S.lambdaFun a.val b.val⟩ = (a * b) * ⟨D S a.val b.val⟩
      rw [mul_assoc]; congr 1; apply Twist.ext
      rw [Twist.val_mul, dualForm_ann_right h hodd (D_mem_ann h a.val b.val), mul_one, lambdaFun_eq_mul_D h]
    have hz := mem_dual_ann h hodd (D_mem_ann h a.val b.val)
    rwa [hcirc, ann_mul_comm hz, mul_inv_cancel_right]

/-- The dual has the same order. -/
theorem card_dual : Nat.card (Dual S h hodd) = Nat.card B := by
  have _ := ‹Finite B›; exact Nat.card_congr ⟨Twist.val, Twist.mk, fun _ => rfl, fun _ => rfl⟩

/-- **Theorem 2, involution:** the dual of `B̂` is `B`, on the same underlying set. -/
theorem dual_dual : ∃ e : BraceIso S (dual (dual S h hodd) (dual_abelianModAnn h hodd) ((card_dual h hodd).symm ▸ hodd)),
    ∀ b, e.toFun b = ⟨⟨b⟩⟩ := by
  set S' := dual S h hodd; set h' := dual_abelianModAnn h hodd
  set hodd' : Odd (Nat.card (Dual S h hodd)) := (card_dual h hodd).symm ▸ hodd
  have hD' : ∀ u v : Dual S h hodd, D S' u v = ⟨D S u.val v.val⟩ := fun u v => by
    have hlam : S'.lambdaFun u v = v * ⟨D S u.val v.val⟩ := Twist.ext <| by
      rw [lambdaFun_twist, Twist.val_mul, dualForm_ann_right h hodd (D_mem_ann h _ _), mul_one, lambdaFun_eq_mul_D h]
    rw [D, hlam, ann_mul_comm (mem_dual_ann h hodd (D_mem_ann h _ _)), mul_inv_cancel_right]
  have hcc' : ∀ u v : Dual S h hodd, (S'.circComm u v).val = ⁅u.val, v.val⁆⁻¹ := fun u v => by
    rw [circComm_eq h', dual_comm_eq h hodd, hD', hD']
    change (⟨(S.circComm u.val v.val)⁻¹⟩ * ⟨D S u.val v.val⟩ * (⟨(D S v.val u.val)⁻¹⟩ : Dual S h hodd)).val = _
    rw [Twist.val_mul, Twist.val_mul, dualForm_ann_right h hodd (D_mem_ann h _ _),
      dualForm_ann_right h hodd (inv_mem (D_mem_ann h _ _)), mul_one, mul_one, circComm_eq h, mul_inv_rev,
      mul_inv_rev, inv_inv, mul_assoc (D S v.val u.val), mul_assoc ((D S u.val v.val)⁻¹),
      ← ann_mul_comm (inv_mem (comm_mem_ann h u.val v.val)), ← mul_assoc ((D S u.val v.val)⁻¹),
      inv_mul_cancel, one_mul, ann_mul_comm (inv_mem (comm_mem_ann h u.val v.val)), mul_assoc, mul_inv_cancel, mul_one]
  have hω' : ∀ u v : Dual S h hodd, ((dualForm S' h' hodd').toFun u v).val = ((dualForm S h hodd).toFun u.val v.val)⁻¹ := fun u v => by
    change (half (⁅u, v⁆ * S'.circComm u v)).val⁻¹ = ((half (⁅u.val, v.val⁆ * S.circComm u.val v.val))⁻¹)⁻¹
    rw [inv_inv, half, twist_pow_val, card_dual h hodd, Twist.val_mul, dual_comm_eq h hodd, hcc',
      dualForm_ann_right h hodd (inv_mem (comm_mem_ann h _ _)), mul_one, ← mul_inv_rev, inv_pow, inv_inv]; rfl
  have hmul : ∀ a b : B, (⟨⟨a * b⟩⟩ : Dual S' h' hodd') = ⟨⟨a⟩⟩ * ⟨⟨b⟩⟩ := fun a b => Twist.ext <| Twist.ext <| by
    rw [Twist.val_mul, Twist.val_mul, Twist.val_mul, hω',
      dualForm_ann_right h hodd (inv_mem ((dualForm S h hodd).mem_annihilator a b)), mul_one, mul_inv_cancel_right]
  refine ⟨⟨⟨fun b => ⟨⟨b⟩⟩, hmul, fun a b => ?_⟩, fun x => x.val.val, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  change (⟨⟨S.circ a b⟩⟩ : Dual S' h' hodd') = ⟨⟨a⟩⟩ * ⟨S'.lambdaFun ⟨a⟩ ⟨b⟩⟩
  rw [show S'.lambdaFun ⟨a⟩ ⟨b⟩ = ⟨S.lambdaFun a b⟩ from Twist.ext (lambdaFun_twist _ _ _), ← hmul, circ_eq]; rfl

omit [Finite B] in
/-- `f` preserves both operations. -/
def IsBraceMap {C : Type*} [Group C] (S : SkewBrace B) (T : SkewBrace C) (f : B → C) : Prop :=
  (∀ a b, f (a * b) = f a * f b) ∧ ∀ a b, f (S.circ a b) = T.circ (f a) (f b)

private theorem isBraceMap_dual {C : Type*} [Group C] [Finite C] {T : SkewBrace C}
    (hT : T.AbelianModAnn) (hoddT : Odd (Nat.card C)) (f : B ≃ C) (hf : IsBraceMap S T f) :
    IsBraceMap (dual S h hodd) (dual T hT hoddT) (fun u => ⟨f u.val⟩) := by
  have _ := ‹Finite B›; have _ := ‹Finite C›
  let fm : B ≃* C := MulEquiv.mk f hf.1
  let fc : CircElem S ≃* CircElem T := MulEquiv.mk ⟨fun x => ⟨f x.val⟩, fun y => ⟨f.symm y.val⟩,
    fun x => CircElem.ext (f.symm_apply_apply x.val), fun y => CircElem.ext (f.apply_symm_apply y.val)⟩
    (fun a b => CircElem.ext (hf.2 a.val b.val))
  have hω : ∀ a b, f ((dualForm S h hodd).toFun a b) = (dualForm T hT hoddT).toFun (f a) (f b) := fun a b => by
    change fm (half (⁅a, b⁆ * S.circComm a b))⁻¹ = (half (⁅f a, f b⁆ * T.circComm (f a) (f b)))⁻¹
    rw [map_inv, half, map_pow, Nat.card_congr f, map_mul, map_commutatorElement,
      show fm (S.circComm a b) = T.circComm (f a) (f b) from congrArg CircElem.val (map_commutatorElement fc ⟨a⟩ ⟨b⟩)]; rfl
  have hmul : ∀ u v : Dual S h hodd, (⟨f (u * v).val⟩ : Dual T hT hoddT) = ⟨f u.val⟩ * ⟨f v.val⟩ :=
    fun u v => Twist.ext <| by rw [Twist.val_mul, Twist.val_mul, hf.1, hf.1, hω]
  refine ⟨hmul, fun u v => ?_⟩
  change (⟨f (u * ⟨S.lambdaFun u.val v.val⟩).val⟩ : Dual T hT hoddT) = ⟨f u.val⟩ * ⟨T.lambdaFun (f u.val) (f v.val)⟩
  rw [hmul, show f (S.lambdaFun u.val v.val) = T.lambdaFun (f u.val) (f v.val) by
    change fm (u.val⁻¹ * S.circ u.val v.val) = (f u.val)⁻¹ * T.circ (f u.val) (f v.val)
    rw [map_mul, map_inv]; exact congrArg ((f u.val)⁻¹ * ·) (hf.2 u.val v.val)]

/-- **Theorem 2, `Aut(B̂) = Aut(B)`,** in the form used on isomorphism classes: a bijection `f : B → C` is an isomorphism of
skew braces if and only if it is one of the duals. Take `C = B` for automorphisms. -/
theorem isBraceMap_dual_iff {C : Type*} [Group C] [Finite C] {T : SkewBrace C} (hT : T.AbelianModAnn)
    (hoddT : Odd (Nat.card C)) (f : B ≃ C) :
    IsBraceMap S T f ↔ IsBraceMap (dual S h hodd) (dual T hT hoddT) (fun u => ⟨f u.val⟩) := by
  refine ⟨isBraceMap_dual h hodd hT hoddT f, fun hg => ?_⟩
  let g : Dual S h hodd ≃ Dual T hT hoddT := ⟨fun u => ⟨f u.val⟩, fun v => ⟨f.symm v.val⟩,
    fun u => Twist.ext (f.symm_apply_apply u.val), fun v => Twist.ext (f.apply_symm_apply v.val)⟩
  have hg2 := isBraceMap_dual (dual_abelianModAnn h hodd) ((card_dual h hodd).symm ▸ hodd)
    (dual_abelianModAnn hT hoddT) ((card_dual hT hoddT).symm ▸ hoddT) g hg
  obtain ⟨eS, heS⟩ := dual_dual h hodd; obtain ⟨eT, heT⟩ := dual_dual hT hoddT
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h1 := hg2.1 (eS.toFun a) (eS.toFun b); rw [← eS.map_mul', heS, heS, heS] at h1
    have h2 := eT.map_mul' (f a) (f b); rw [heT, heT, heT] at h2
    exact congrArg (fun x => x.val.val) (h1.trans h2.symm)
  · have h1 := hg2.2 (eS.toFun a) (eS.toFun b); rw [← eS.map_circ', heS, heS, heS] at h1
    have h2 := eT.map_circ' (f a) (f b); rw [heT, heT, heT] at h2
    exact congrArg (fun x => x.val.val) (h1.trans h2.symm)

end SkewBrace
end SkewBraces
