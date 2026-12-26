import SkewBraces.Defs

/-!
# Skew braces and regular subgroups of the holomorph

Thesis, Chapter 2, Lemmas `L1B` and `L2B` (Lemmas 2.3.3 and 2.3.4) and
Proposition `P1B`: the two identities coincide, the maps `λ_a` are
automorphisms of the additive group, `λ` is a homomorphism, `a ↦ m_a` embeds
`(B, ⊙)` as a regular subgroup of `Hol(B, ⊕)`, and `Aut`-conjugacy of regular
subgroups is equivalent to isomorphism of the corresponding skew braces.
-/

namespace SkewBraces

variable {B : Type*} [Group B]

/-! ### The circle group of a skew brace -/

/-- The underlying set of `S`, carrying the group law `⊙` rather than `⊕`. -/
@[ext]
structure CircElem (S : SkewBrace B) where
  /-- The underlying element of the additive group. -/
  val : B

namespace CircElem

variable {S : SkewBrace B}

instance : Mul (CircElem S) where
  mul a b := ⟨S.circ a.val b.val⟩

instance : One (CircElem S) where
  one := ⟨S.circOne⟩

instance : Inv (CircElem S) where
  inv a := ⟨S.circInv a.val⟩

@[simp] theorem val_mul (a b : CircElem S) : (a * b).val = S.circ a.val b.val := rfl
@[simp] theorem val_one : (1 : CircElem S).val = S.circOne := rfl
@[simp] theorem val_inv (a : CircElem S) : a⁻¹.val = S.circInv a.val := rfl

/-- `(B, ⊙)` is a group. The additive group structure on `B` is left unchanged. -/
instance : Group (CircElem S) :=
  Group.ofLeftAxioms
    (fun a b c => CircElem.ext (S.circ_assoc a.val b.val c.val))
    (fun a => CircElem.ext (S.one_circ a.val))
    (fun a => CircElem.ext (S.inv_circ a.val))

end CircElem

namespace SkewBrace

variable (S : SkewBrace B)

/-- Left multiplication by `a` in `(B, ⊙)` sends the additive identity to `a`.
On paper: `a ⊙ 0 = (a ⊙ 0) ⊖ a ⊕ (a ⊙ 0)`, so `a ⊙ 0 = a`. -/
theorem circ_one_add (a : B) : S.circ a 1 = a := by
  have h := S.brace a 1 1
  rw [mul_one, mul_assoc, left_eq_mul, inv_mul_eq_one] at h
  exact h.symm

/-- The two identity elements of a skew brace coincide: `0 = 1`. -/
theorem circOne_eq_one : S.circOne = 1 :=
  (circ_one_add S S.circOne).symm.trans (S.one_circ 1)

/-- The additive identity is a left identity for `⊙`. -/
theorem one_circ_add (b : B) : S.circ 1 b = b := by
  simpa [circOne_eq_one] using S.one_circ b

/-- `a ⊙ (⊖ b) = a ⊖ (a ⊙ b) ⊕ a`. -/
theorem circ_inv_add (a b : B) : S.circ a b⁻¹ = a * (S.circ a b)⁻¹ * a := by
  have h := S.brace a b b⁻¹
  rw [mul_inv_cancel, circ_one_add] at h
  exact (eq_inv_mul_of_mul_eq h.symm).trans (by simp [mul_assoc])

/-- Left multiplication in `(B, ⊙)` is injective. -/
theorem circ_left_injective (a : B) : Function.Injective (S.circ a) := fun _ _ h =>
  congrArg CircElem.val (mul_left_cancel (a := (⟨a⟩ : CircElem S)) (CircElem.ext h))

/-- The right inverse in `(B, ⊙)`: `a ⊙ a⁻¹ = 1`. -/
theorem circ_inv_right (a : B) : S.circ a (S.circInv a) = S.circOne :=
  congrArg CircElem.val (mul_inv_cancel (⟨a⟩ : CircElem S))

/-- The map `λ_a(b) = ⊖ a ⊕ (a ⊙ b)`. -/
def lambdaFun (a b : B) : B := a⁻¹ * S.circ a b

@[simp]
theorem lambdaFun_apply (a b : B) : S.lambdaFun a b = a⁻¹ * S.circ a b :=
  rfl

theorem lambdaFun_one (a : B) : S.lambdaFun a 1 = 1 := by
  simp [circ_one_add]

theorem lambdaFun_mul (a b c : B) :
    S.lambdaFun a (b * c) = S.lambdaFun a b * S.lambdaFun a c := by
  simp [S.brace, mul_assoc]

theorem lambdaFun_injective (a : B) : Function.Injective (S.lambdaFun a) := fun _ _ h =>
  circ_left_injective S a (mul_left_cancel h)

theorem lambdaFun_surjective (a : B) : Function.Surjective (S.lambdaFun a) := by
  intro y
  refine ⟨S.circ (S.circInv a) (a * y), ?_⟩
  simp only [lambdaFun_apply]
  rw [← S.circ_assoc, circ_inv_right, S.one_circ]
  simp

theorem lambdaFun_bijective (a : B) : Function.Bijective (S.lambdaFun a) :=
  ⟨lambdaFun_injective S a, lambdaFun_surjective S a⟩

/-- `λ_a` as a homomorphism of the additive group. -/
def lambdaHom (a : B) : B →* B where
  toFun := S.lambdaFun a
  map_one' := lambdaFun_one S a
  map_mul' := lambdaFun_mul S a

/-- `λ_a ∈ Aut(B, ⊕)`. -/
noncomputable def lambdaAut (a : B) : MulAut B :=
  MulEquiv.ofBijective (S.lambdaHom a) (lambdaFun_bijective S a)

@[simp]
theorem lambdaAut_apply (a b : B) : S.lambdaAut a b = S.lambdaFun a b :=
  rfl

/-- `λ_{a ⊙ b} = λ_a ∘ λ_b`. -/
theorem lambdaFun_comp (a b c : B) :
    S.lambdaFun a (S.lambdaFun b c) = S.lambdaFun (S.circ a b) c := by
  simp only [lambdaFun_apply]
  rw [S.brace, circ_inv_add, ← S.circ_assoc]
  simp [mul_assoc]

theorem lambdaAut_circ (a b : B) : S.lambdaAut (S.circ a b) = S.lambdaAut a * S.lambdaAut b :=
  MulEquiv.ext fun c => (lambdaFun_comp S a b c).symm

theorem lambdaAut_circOne : S.lambdaAut S.circOne = 1 := by
  ext b
  simp [circOne_eq_one, one_circ_add]

/-- The holomorph element `m_a = [a, λ_a]`. Then `m_a • b = a ⊙ b`. -/
noncomputable def holEmbedding (a : B) : Hol B := ⟨a, S.lambdaAut a⟩

@[simp]
theorem holEmbedding_left (a : B) : (S.holEmbedding a).left = a :=
  rfl

@[simp]
theorem holEmbedding_right (a : B) : (S.holEmbedding a).right = S.lambdaAut a :=
  rfl

theorem holAct_holEmbedding (a b : B) : holAct (S.holEmbedding a) b = S.circ a b := by
  simp [holAct, lambdaFun]

theorem holEmbedding_circOne : S.holEmbedding S.circOne = 1 := by
  apply SemidirectProduct.ext
  · simp [circOne_eq_one]
  · simp [lambdaAut_circOne]

theorem holEmbedding_circ (a b : B) :
    S.holEmbedding (S.circ a b) = S.holEmbedding a * S.holEmbedding b := by
  apply SemidirectProduct.ext
  · -- left: `a ⊙ b = a ⊕ λ_a(b)`
    simp [holEmbedding, lambdaFun]
  · simp [lambdaAut_circ]

theorem holEmbedding_circInv (a : B) : S.holEmbedding (S.circInv a) = (S.holEmbedding a)⁻¹ := by
  have h : S.holEmbedding (S.circInv a) * S.holEmbedding a = 1 := by
    rw [← holEmbedding_circ, S.inv_circ, holEmbedding_circOne]
  exact eq_inv_of_mul_eq_one_left h

theorem holEmbedding_injective : Function.Injective S.holEmbedding := by
  intro a b h
  simpa using congrArg SemidirectProduct.left h

/-- The image of `m` as a subgroup of `Hol(B, ⊕)`. -/
noncomputable def toSubgroup : Subgroup (Hol B) where
  carrier := Set.range S.holEmbedding
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨S.circ a b, holEmbedding_circ S a b⟩
  one_mem' := ⟨S.circOne, holEmbedding_circOne S⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨S.circInv a, holEmbedding_circInv S a⟩

theorem mem_toSubgroup {h : Hol B} : h ∈ S.toSubgroup ↔ ∃ a : B, S.holEmbedding a = h :=
  Iff.rfl

/-- Evaluation at `1` on the image of `m` is the identity of `B`, hence bijective. -/
theorem isRegular_toSubgroup : IsRegular S.toSubgroup := by
  rw [isRegular_iff_bijective]
  refine ⟨?_, fun σ => ⟨⟨_, σ, rfl⟩, by simp [holAct_holEmbedding, circ_one_add]⟩⟩
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  simp only [holAct_holEmbedding, circ_one_add] at h
  subst h
  rfl

/-- A skew brace is determined by `⊙`. -/
theorem ext_circ {S T : SkewBrace B} (h : ∀ a b, S.circ a b = T.circ a b) : S = T := by
  refine SkewBrace.ext (funext₂ h) (S.circOne_eq_one.trans T.circOne_eq_one.symm) (funext fun a => ?_)
  apply S.circ_left_injective a
  rw [S.circ_inv_right, h, T.circ_inv_right, S.circOne_eq_one, T.circOne_eq_one]

end SkewBrace

/-! ### The brace recovered from a regular subgroup -/

variable {N : Type*} [Group N]

/-- Evaluation at `1`, as an equivalence `H ≃ N`, for a regular subgroup `H`. -/
noncomputable def evalEquiv (H : Subgroup (Hol N)) (hreg : IsRegular H) : H ≃ N :=
  Equiv.ofBijective (fun h : H => holAct (h : Hol N) 1) ((isRegular_iff_bijective H).mp hreg)

/-- The unique element of `H` that sends `1` to `σ`. -/
noncomputable def transporter (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) : Hol N :=
  (evalEquiv H hreg).symm σ

theorem transporter_mem (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    transporter H hreg σ ∈ H :=
  ((evalEquiv H hreg).symm σ).property

theorem holAct_transporter (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    holAct (transporter H hreg σ) 1 = σ :=
  (evalEquiv H hreg).apply_symm_apply σ

/-- Every element of `H` that sends `1` to `σ` is the transporter of `σ`. -/
theorem transporter_eq_of_holAct (H : Subgroup (Hol N)) (hreg : IsRegular H)
    {h : Hol N} (hh : h ∈ H) {σ : N} (hact : holAct h 1 = σ) : transporter H hreg σ = h := by
  subst hact
  exact congrArg Subtype.val ((evalEquiv H hreg).symm_apply_apply ⟨h, hh⟩)

theorem transporter_left (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    (transporter H hreg σ).left = σ := by
  simpa [holAct] using holAct_transporter H hreg σ

/-- The circle operation recovered from a regular subgroup: `σ ⊙ τ = h_σ • τ`. -/
noncomputable def circOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ τ : N) : N :=
  holAct (transporter H hreg σ) τ

/-- The skew brace on `N` attached to a regular subgroup of `Hol N`. -/
noncomputable def braceOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) : SkewBrace N where
  circ := circOfRegular H hreg
  circOne := 1
  circInv σ := holAct ((evalEquiv H hreg).symm σ : Hol N)⁻¹ 1
  circ_assoc σ τ ρ := by
    -- `(σ ⊙ τ) ⊙ ρ = h_σ h_τ • ρ = σ ⊙ (τ ⊙ ρ)`
    have h : transporter H hreg (circOfRegular H hreg σ τ) = transporter H hreg σ * transporter H hreg τ :=
      transporter_eq_of_holAct H hreg (mul_mem (transporter_mem H hreg σ) (transporter_mem H hreg τ))
        (by rw [holAct_mul, holAct_transporter]; rfl)
    rw [circOfRegular, h, holAct_mul]
    rfl
  one_circ σ := by
    rw [circOfRegular, transporter_eq_of_holAct H hreg H.one_mem (holAct_one 1), holAct_one]
  circ_one σ := holAct_transporter H hreg σ
  inv_circ σ := by
    -- `h_{σ⁻¹} = h_σ⁻¹`, so `h_{σ⁻¹} • σ = h_σ⁻¹ • (h_σ • 1) = 1`
    change holAct (transporter H hreg (holAct (transporter H hreg σ)⁻¹ 1)) σ = 1
    rw [transporter_eq_of_holAct H hreg (H.inv_mem (transporter_mem H hreg σ)) rfl]
    nth_rw 2 [← holAct_transporter H hreg σ]
    rw [← holAct_mul, inv_mul_cancel, holAct_one]
  brace σ τ ρ := by
    -- `h_σ • (τ ⊕ ρ) = (h_σ • τ) ⊖ (h_σ • 1) ⊕ (h_σ • ρ)`
    simp [circOfRegular, holAct, transporter_left, mul_assoc]

/-- For the regular subgroup of a brace, the transporter of `a` is `m_a`. -/
theorem transporter_toSubgroup (S : SkewBrace B) (a : B) :
    transporter S.toSubgroup (SkewBrace.isRegular_toSubgroup S) a = S.holEmbedding a :=
  transporter_eq_of_holAct _ _ (S.mem_toSubgroup.mpr ⟨a, rfl⟩) (by rw [S.holAct_holEmbedding, S.circ_one_add])

/-- Starting from a skew brace, forming the regular subgroup, and recovering a brace
returns the original circle operation. -/
theorem circOfRegular_toSubgroup (S : SkewBrace B) (a b : B) :
    circOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S) a b = S.circ a b := by
  simp [circOfRegular, transporter_toSubgroup, SkewBrace.holAct_holEmbedding]

/-- For the brace recovered from `H`, the embedding of `σ` is the transporter of `σ`. -/
theorem holEmbedding_braceOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    (braceOfRegular H hreg).holEmbedding σ = transporter H hreg σ := by
  refine SemidirectProduct.ext (transporter_left H hreg σ).symm (MulEquiv.ext fun τ => ?_)
  -- `λ_σ(τ) = ⊖σ ⊕ (h_σ • τ) = h_σ.right τ`
  change σ⁻¹ * ((transporter H hreg σ).left * (transporter H hreg σ).right τ) = _
  rw [transporter_left, inv_mul_cancel_left]

/-- Starting from a skew brace, forming the regular subgroup, and recovering a brace
returns the original skew brace. -/
theorem braceOfRegular_toSubgroup (S : SkewBrace B) :
    braceOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S) = S :=
  SkewBrace.ext_circ (circOfRegular_toSubgroup S)

/-- The regular subgroup of the brace recovered from `H` is `H` itself. -/
theorem toSubgroup_braceOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) :
    (braceOfRegular H hreg).toSubgroup = H := by
  ext h
  constructor
  · rintro ⟨σ, rfl⟩
    rw [holEmbedding_braceOfRegular]
    exact transporter_mem H hreg σ
  · intro hh
    exact ⟨holAct h 1, (holEmbedding_braceOfRegular H hreg _).trans
      (transporter_eq_of_holAct H hreg hh rfl)⟩

/-- The embedding `a ↦ m_a`, as a homomorphism from `(B, ⊙)` into `Hol(B, ⊕)`. -/
noncomputable def SkewBrace.circHom (S : SkewBrace B) : CircElem S →* S.toSubgroup where
  toFun a := ⟨S.holEmbedding a.val, ⟨a.val, rfl⟩⟩
  map_one' := Subtype.ext S.holEmbedding_circOne
  map_mul' a b := Subtype.ext (S.holEmbedding_circ a.val b.val)

theorem SkewBrace.circHom_bijective (S : SkewBrace B) : Function.Bijective S.circHom :=
  ⟨fun _ _ h => CircElem.ext (S.holEmbedding_injective (congrArg Subtype.val h)),
    fun ⟨_, a, ha⟩ => ⟨⟨a⟩, Subtype.ext ha⟩⟩

/-- `(B, ⊙)` is isomorphic to the regular subgroup of `Hol(B, ⊕)` attached to the brace. -/
noncomputable def SkewBrace.circMulEquiv (S : SkewBrace B) : CircElem S ≃* S.toSubgroup :=
  MulEquiv.ofBijective S.circHom S.circHom_bijective

/-- A homomorphism of skew braces is a map preserving both group laws. -/
structure BraceHom {C : Type*} [Group C] (S : SkewBrace B) (T : SkewBrace C) where
  toFun : B → C
  map_mul' : ∀ a b, toFun (a * b) = toFun a * toFun b
  map_circ' : ∀ a b, toFun (S.circ a b) = T.circ (toFun a) (toFun b)

/-- An isomorphism of skew braces. -/
structure BraceIso {C : Type*} [Group C] (S : SkewBrace B) (T : SkewBrace C) extends
    BraceHom S T where
  invFun : C → B
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ c, toFun (invFun c) = c

namespace BraceHom

variable {C : Type*} [Group C] {S : SkewBrace B} {T : SkewBrace C}

/-- A brace homomorphism preserves the additive identity. -/
theorem map_one (f : BraceHom S T) : f.toFun 1 = 1 :=
  mul_eq_left.mp ((f.map_mul' 1 1).symm.trans (by rw [mul_one]))

/-- The additive homomorphism underlying a brace homomorphism. -/
def toMonoidHom (f : BraceHom S T) : B →* C where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul'

end BraceHom

namespace BraceIso

variable {S T : SkewBrace B}

theorem bijective (f : BraceIso S T) : Function.Bijective f.toFun :=
  ⟨fun a b h => by rw [← f.left_inv a, ← f.left_inv b, h],
    fun c => ⟨f.invFun c, f.right_inv c⟩⟩

/-- A brace isomorphism of braces on the same additive group is an additive automorphism. -/
noncomputable def toMulAut (f : BraceIso S T) : MulAut B :=
  MulEquiv.ofBijective f.toMonoidHom f.bijective

@[simp]
theorem toMulAut_apply (f : BraceIso S T) (a : B) : f.toMulAut a = f.toFun a :=
  rfl

end BraceIso

/-! ### `Aut N`-conjugacy and brace isomorphism -/

/-- Conjugation in `Hol N` by an element of `Aut N`. -/
def autConjHom (α : MulAut N) : Hol N →* Hol N :=
  (MulAut.conj (SemidirectProduct.inr α : Hol N)).toMonoidHom

theorem autConjHom_apply (α : MulAut N) (h : Hol N) :
    autConjHom α h = ⟨α h.left, α * h.right * α⁻¹⟩ := by
  apply SemidirectProduct.ext
  · -- `[1, α] [η, β] [1, α⁻¹]` has left component `α η`
    simp [autConjHom, MulAut.conj_apply]
  · simp [autConjHom, MulAut.conj_apply]

/-- Conjugation by `α` intertwines the holomorph action with `α`. -/
theorem holAct_autConjHom (α : MulAut N) (h : Hol N) (σ : N) :
    holAct (autConjHom α h) (α σ) = α (holAct h σ) := by
  -- `(α η) * (α β α⁻¹) (α σ) = α (η * β σ)`
  simp [holAct, autConjHom_apply, MulAut.mul_apply]

/-- If `f` is a brace isomorphism, then `m_{f(a)}` is the conjugate of `m_a` by `f`. -/
theorem holEmbedding_braceIso {S T : SkewBrace B} (f : BraceIso S T) (a : B) :
    autConjHom f.toMulAut (S.holEmbedding a) = T.holEmbedding (f.toFun a) := by
  rw [autConjHom_apply]
  refine SemidirectProduct.ext rfl (MulEquiv.ext fun c => ?_)
  obtain ⟨b, rfl⟩ := f.toMulAut.surjective c
  -- `f(⊖a ⊕ (a ⊙ b)) = ⊖f(a) ⊕ (f(a) ⊙ f(b))`
  change f.toMulAut (S.lambdaFun a (f.toMulAut⁻¹ (f.toMulAut b))) = (f.toFun a)⁻¹ * T.circ (f.toFun a) (f.toFun b)
  rw [MulAut.inv_apply_self, S.lambdaFun_apply, map_mul, map_inv, ← f.map_circ']
  rfl

/-- Isomorphic braces on the same additive group have `Aut`-conjugate regular subgroups. -/
theorem autConj_toSubgroup_of_braceIso {S T : SkewBrace B} (f : BraceIso S T) :
    AutConj B S.toSubgroup T.toSubgroup := by
  refine ⟨f.toMulAut, SetLike.coe_injective ?_⟩
  change Set.range T.holEmbedding = autConjHom f.toMulAut '' Set.range S.holEmbedding
  rw [← Set.range_comp, ← f.bijective.2.range_comp]
  exact congrArg Set.range (funext fun a => (holEmbedding_braceIso f a).symm)

/-- `Aut N`-conjugate regular subgroups give isomorphic recovered braces. -/
noncomputable def braceIso_of_autConj {H K : Subgroup (Hol N)}
    (hH : IsRegular H) (hK : IsRegular K) {α : MulAut N}
    (hconj : K = H.map (autConjHom α)) :
    BraceIso (braceOfRegular H hH) (braceOfRegular K hK) where
  toFun := α
  invFun := α.symm
  left_inv := α.left_inv
  right_inv := α.right_inv
  map_mul' := α.map_mul
  map_circ' σ τ := by
    -- `h_{ασ} = α h_σ α⁻¹`, so `(ασ) ⊙ (ατ) = α (σ ⊙ τ)`
    have hmem : autConjHom α (transporter H hH σ) ∈ K := by
      rw [hconj]
      exact Subgroup.mem_map_of_mem _ (transporter_mem H hH σ)
    have htrans : transporter K hK (α σ) = autConjHom α (transporter H hH σ) := by
      refine transporter_eq_of_holAct K hK hmem ?_
      rw [← map_one α, holAct_autConjHom, holAct_transporter]
    -- `α (σ ⊙ τ) = (α σ) ⊙ (α τ)`
    change α (holAct (transporter H hH σ) τ) =
      holAct (transporter K hK (α σ)) (α τ)
    rw [htrans, holAct_autConjHom]

/-- For regular subgroups of `Hol N`, `Aut N`-conjugacy is equivalent to isomorphism of the
recovered skew braces. This is the core of Proposition `P1B`, for braces on the same
additive group. -/
theorem autConj_iff_nonempty_braceIso (H K : Subgroup (Hol N))
    (hH : IsRegular H) (hK : IsRegular K) :
    AutConj N H K ↔
      Nonempty (BraceIso (braceOfRegular H hH) (braceOfRegular K hK)) := by
  constructor
  · rintro ⟨α, hα⟩
    -- `AutConj` uses the same conjugation map as `autConjHom`.
    exact ⟨braceIso_of_autConj hH hK (by simpa [autConjHom] using hα)⟩
  · rintro ⟨f⟩
    have hconj := autConj_toSubgroup_of_braceIso f
    simpa [toSubgroup_braceOfRegular] using hconj

/-! ### `eTilde` and isomorphism classes of skew braces -/

/-- The identity isomorphism of a skew brace. -/
def BraceIso.refl (S : SkewBrace B) : BraceIso S S where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_circ' _ _ := rfl

/-- The inverse of a skew brace isomorphism. -/
def BraceIso.symm {C : Type*} [Group C] {S : SkewBrace B} {T : SkewBrace C}
    (f : BraceIso S T) : BraceIso T S where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_mul' a b := by
    rw [← f.left_inv (f.invFun a * f.invFun b), f.map_mul', f.right_inv, f.right_inv]
  map_circ' a b := by
    rw [← f.left_inv (S.circ (f.invFun a) (f.invFun b)), f.map_circ', f.right_inv, f.right_inv]

/-- The composition of two skew brace isomorphisms. -/
def BraceIso.trans {C D : Type*} [Group C] [Group D]
    {S : SkewBrace B} {T : SkewBrace C} {U : SkewBrace D}
    (f : BraceIso S T) (g : BraceIso T U) : BraceIso S U where
  toFun a := g.toFun (f.toFun a)
  invFun d := f.invFun (g.invFun d)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv d := by rw [f.right_inv, g.right_inv]
  map_mul' a b := by rw [f.map_mul', g.map_mul']
  map_circ' a b := by rw [f.map_circ', g.map_circ']

/-- Skew braces on `N` with multiplicative group `(N, ⊙)` isomorphic to `G`. -/
def GSkewBrace (G N : Type*) [Group G] [Group N] : Type _ :=
  {S : SkewBrace N // Nonempty (CircElem S ≃* G)}

/-- Isomorphism of skew braces on `N` as a `Setoid` on `GSkewBrace G N`. -/
def braceIsoSetoid (G N : Type*) [Group G] [Group N] : Setoid (GSkewBrace G N) where
  r S T := Nonempty (BraceIso S.val T.val)
  iseqv := ⟨fun S => ⟨BraceIso.refl S.val⟩,
    fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Isomorphism classes of skew braces on `N` with multiplicative group isomorphic to `G`. -/
abbrev BraceIsoClasses (G N : Type*) [Group G] [Group N] : Type _ :=
  Quotient (braceIsoSetoid G N)

/-- Regular subgroups of `Hol N` isomorphic to `G` correspond bijectively to skew braces on `N`
with multiplicative group isomorphic to `G`. -/
noncomputable def regSubEquivGSkewBrace (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N] :
    RegSub G N ≃ GSkewBrace G N where
  toFun H :=
    ⟨braceOfRegular H.val H.property.1,
      let ⟨e⟩ := H.property.2
      ⟨((braceOfRegular H.val H.property.1).circMulEquiv.trans
        (MulEquiv.subgroupCongr (toSubgroup_braceOfRegular H.val H.property.1))).trans e⟩⟩
  invFun S :=
    ⟨S.val.toSubgroup, S.val.isRegular_toSubgroup,
      let ⟨e⟩ := S.property
      ⟨S.val.circMulEquiv.symm.trans e⟩⟩
  left_inv H := Subtype.ext (toSubgroup_braceOfRegular H.val H.property.1)
  right_inv S := Subtype.ext (braceOfRegular_toSubgroup S.val)

/-- `Aut N`-conjugacy classes of regular subgroups of `Hol N` isomorphic to `G` are in bijection
with isomorphism classes of skew braces on `N` with multiplicative group isomorphic to `G`. -/
noncomputable def autConjQuotEquivBraceIsoClasses (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N] :
    Quot (fun H K : RegSub G N => AutConj N H.val K.val) ≃ BraceIsoClasses G N :=
  Quot.congr (regSubEquivGSkewBrace G N) fun H K =>
    autConj_iff_nonempty_braceIso H.val K.val H.property.1 K.property.1

/-- `ẽ(G, N)` equals the number of isomorphism classes of skew braces `S` on `N`
with `CircElem S ≃* G`. -/
theorem eTilde_eq_card_braceIsoClasses (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N] :
    eTilde G N = Nat.card (BraceIsoClasses G N) :=
  Nat.card_congr (autConjQuotEquivBraceIsoClasses G N)

/-- Transport a skew brace structure from `B` to `N` along an additive isomorphism `e : B ≃* N`. -/
def SkewBrace.transport (S : SkewBrace B) (e : B ≃* N) : SkewBrace N where
  circ a b := e (S.circ (e.symm a) (e.symm b))
  circOne := e S.circOne
  circInv a := e (S.circInv (e.symm a))
  circ_assoc a b c := by simp [S.circ_assoc]
  one_circ a := by simp [S.one_circ]
  circ_one a := by simp [S.circ_one]
  inv_circ a := by simp [S.inv_circ]
  brace a b c := by simp [map_mul, map_inv, S.brace]

/-- The isomorphism from `S` to its transport along `e`. -/
def SkewBrace.transportIso (S : SkewBrace B) (e : B ≃* N) : BraceIso S (S.transport e) :=
  ⟨⟨e, e.map_mul, fun a b => by simp [SkewBrace.transport]⟩, e.symm, e.left_inv, e.right_inv⟩

end SkewBraces
