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

namespace SkewBrace

variable (S : SkewBrace B)

/-- Left multiplication by `a` in `(B, ⊙)` sends the additive identity to `a`.
On paper: `a ⊙ 0 = (a ⊙ 0) ⊖ a ⊕ (a ⊙ 0)`, so `a ⊙ 0 = a`. -/
theorem circ_one_add (a : B) : S.circ a 1 = a := by
  have hbrace : S.circ a 1 = S.circ a 1 * a⁻¹ * S.circ a 1 := by
    simpa using S.brace a 1 1
  have h : (1 : B) = a⁻¹ * S.circ a 1 := by
    apply mul_left_cancel (a := S.circ a 1)
    simpa [mul_assoc] using hbrace
  exact (eq_of_inv_mul_eq_one h.symm).symm

/-- The two identity elements of a skew brace coincide: `0 = 1`. -/
theorem circOne_eq_one : S.circOne = 1 :=
  (circ_one_add S S.circOne).symm.trans (S.one_circ 1)

/-- The additive identity is a left identity for `⊙`. -/
theorem one_circ_add (b : B) : S.circ 1 b = b := by
  simpa [circOne_eq_one] using S.one_circ b

/-- `a ⊙ (⊖ b) = a ⊖ (a ⊙ b) ⊕ a`. -/
theorem circ_inv_add (a b : B) : S.circ a b⁻¹ = a * (S.circ a b)⁻¹ * a := by
  have h1 : S.circ a 1 = a := circ_one_add S a
  have hbrace : S.circ a (b * b⁻¹) = S.circ a b * a⁻¹ * S.circ a b⁻¹ := S.brace a b b⁻¹
  simp only [mul_inv_cancel, h1] at hbrace
  have h : a⁻¹ * S.circ a b⁻¹ = (S.circ a b)⁻¹ * a := by
    apply mul_left_cancel (a := S.circ a b)
    calc
      S.circ a b * (a⁻¹ * S.circ a b⁻¹)
          = S.circ a b * a⁻¹ * S.circ a b⁻¹ := by simp [mul_assoc]
      _ = a := hbrace.symm
      _ = S.circ a b * ((S.circ a b)⁻¹ * a) := by simp
  calc
    S.circ a b⁻¹ = a * (a⁻¹ * S.circ a b⁻¹) := by simp
    _ = a * ((S.circ a b)⁻¹ * a) := by rw [h]
    _ = a * (S.circ a b)⁻¹ * a := by simp [mul_assoc]

/-- Left multiplication in `(B, ⊙)` is injective. -/
theorem circ_left_injective (a : B) : Function.Injective (S.circ a) := by
  intro b c h
  have hb : b = S.circ (S.circInv a) (S.circ a b) := by
    rw [← S.circ_assoc, S.inv_circ, S.one_circ]
  have hc : c = S.circ (S.circInv a) (S.circ a c) := by
    rw [← S.circ_assoc, S.inv_circ, S.one_circ]
  rw [hb, hc, h]

/-- The right inverse in `(B, ⊙)`: `a ⊙ a⁻¹ = 1`. -/
theorem circ_inv_right (a : B) : S.circ a (S.circInv a) = S.circOne := by
  have hleft : S.circ (S.circInv a) (S.circ a (S.circInv a)) = S.circInv a := by
    rw [← S.circ_assoc, S.inv_circ, S.one_circ]
  have hright : S.circ (S.circInv a) S.circOne = S.circInv a := S.circ_one _
  exact circ_left_injective S (S.circInv a) (hleft.trans hright.symm)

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

theorem lambdaFun_injective (a : B) : Function.Injective (S.lambdaFun a) := by
  intro b c h
  have hcirc : S.circ a b = S.circ a c := by
    simpa using congrArg (a * ·) h
  exact circ_left_injective S a hcirc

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

theorem lambdaAut_circ (a b : B) : S.lambdaAut (S.circ a b) = S.lambdaAut a * S.lambdaAut b := by
  ext c
  -- `(λ_a * λ_b) c = λ_a (λ_b c)`
  change S.lambdaFun (S.circ a b) c = S.lambdaFun a (S.lambdaFun b c)
  exact (lambdaFun_comp S a b c).symm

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
    refine ⟨S.circInv a, ?_⟩
    -- `m_{a⁻¹} * m_a = m_1 = 1`, so `m_{a⁻¹} = m_a⁻¹`
    have h : S.holEmbedding (S.circInv a) * S.holEmbedding a = 1 := by
      rw [← holEmbedding_circ, S.inv_circ, holEmbedding_circOne]
    exact eq_inv_of_mul_eq_one_left h

theorem holEmbedding_circInv (a : B) : S.holEmbedding (S.circInv a) = (S.holEmbedding a)⁻¹ := by
  have h : S.holEmbedding (S.circInv a) * S.holEmbedding a = 1 := by
    rw [← holEmbedding_circ, S.inv_circ, holEmbedding_circOne]
  exact eq_inv_of_mul_eq_one_left h

theorem mem_toSubgroup {h : Hol B} : h ∈ S.toSubgroup ↔ ∃ a : B, S.holEmbedding a = h :=
  Iff.rfl

/-- Evaluation at `1` on the image of `m` is the identity of `B`, hence bijective. -/
theorem isRegular_toSubgroup : IsRegular S.toSubgroup := by
  rw [isRegular_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    have hx : holAct (x : Hol B) 1 = a := by
      rw [← ha, holAct_holEmbedding, circ_one_add]
    have hy : holAct (y : Hol B) 1 = b := by
      rw [← hb, holAct_holEmbedding, circ_one_add]
    have hab : a = b := hx.symm.trans (hxy.trans hy)
    apply Subtype.ext
    rw [← ha, ← hb, hab]
  · intro τ
    refine ⟨⟨S.holEmbedding τ, ⟨τ, rfl⟩⟩, ?_⟩
    simp [holAct_holEmbedding, circ_one_add]

end SkewBrace

/-! ### The brace recovered from a regular subgroup -/

variable {N : Type*} [Group N]

/-- Evaluation at `1`, as an equivalence `H ≃ N`, for a regular subgroup `H`. -/
noncomputable def evalEquiv (H : Subgroup (Hol N)) (hreg : IsRegular H) : H ≃ N :=
  Equiv.ofBijective (fun h : H => holAct (h : Hol N) 1) ((isRegular_iff_bijective H).mp hreg)

@[simp]
theorem evalEquiv_apply (H : Subgroup (Hol N)) (hreg : IsRegular H) (h : H) :
    evalEquiv H hreg h = holAct (h : Hol N) 1 :=
  rfl

theorem holAct_evalEquiv_symm (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    holAct ((evalEquiv H hreg).symm σ : Hol N) 1 = σ :=
  (evalEquiv H hreg).apply_symm_apply σ

theorem evalEquiv_symm_holAct (H : Subgroup (Hol N)) (hreg : IsRegular H) (h : H) :
    (evalEquiv H hreg).symm (holAct (h : Hol N) 1) = h :=
  (evalEquiv H hreg).symm_apply_apply h

/-- The unique element of `H` that sends `1` to `σ`. -/
noncomputable def transporter (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) : Hol N :=
  (evalEquiv H hreg).symm σ

theorem transporter_mem (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    transporter H hreg σ ∈ H :=
  ((evalEquiv H hreg).symm σ).property

/-- The circle operation recovered from a regular subgroup: `σ ⊙ τ = h_σ • τ`. -/
noncomputable def circOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ τ : N) : N :=
  holAct (transporter H hreg σ) τ

theorem circOfRegular_eq_eval (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ τ : N) :
    circOfRegular H hreg σ τ =
      evalEquiv H hreg ((evalEquiv H hreg).symm σ * (evalEquiv H hreg).symm τ) := by
  simp [circOfRegular, transporter, evalEquiv_apply, holAct_mul, holAct_evalEquiv_symm]

/-- The skew brace on `N` attached to a regular subgroup of `Hol N`. -/
noncomputable def braceOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) : SkewBrace N where
  circ := circOfRegular H hreg
  circOne := 1
  circInv σ := holAct ((evalEquiv H hreg).symm σ : Hol N)⁻¹ 1
  circ_assoc σ τ ρ := by
    -- `(σ ⊙ τ) ⊙ ρ = h_σ h_τ • ρ = σ ⊙ (τ ⊙ ρ)`
    have hmul : (evalEquiv H hreg).symm (circOfRegular H hreg σ τ) =
        (evalEquiv H hreg).symm σ * (evalEquiv H hreg).symm τ := by
      rw [circOfRegular_eq_eval, Equiv.symm_apply_apply]
    change holAct (transporter H hreg (circOfRegular H hreg σ τ)) ρ =
      holAct (transporter H hreg σ) (holAct (transporter H hreg τ) ρ)
    simp only [transporter]
    rw [hmul, Subgroup.coe_mul, holAct_mul]
  one_circ σ := by
    have h1 : (evalEquiv H hreg).symm 1 = 1 := by
      apply (evalEquiv H hreg).injective
      simp [holAct_one]
    simp [circOfRegular, transporter, h1, holAct_one]
  circ_one σ := holAct_evalEquiv_symm H hreg σ
  inv_circ σ := by
    -- `h_{σ⁻¹} = h_σ⁻¹`, so `h_{σ⁻¹} • σ = h_σ⁻¹ • (h_σ • 1) = 1`
    have hinv : (evalEquiv H hreg).symm (holAct ((evalEquiv H hreg).symm σ : Hol N)⁻¹ 1) =
        ((evalEquiv H hreg).symm σ)⁻¹ :=
      evalEquiv_symm_holAct H hreg ((evalEquiv H hreg).symm σ)⁻¹
    change holAct (↑((evalEquiv H hreg).symm
        (holAct ((evalEquiv H hreg).symm σ : Hol N)⁻¹ 1))) σ = 1
    rw [hinv, Subgroup.coe_inv]
    nth_rw 2 [← holAct_evalEquiv_symm H hreg σ]
    rw [← holAct_mul, inv_mul_cancel, holAct_one]
  brace σ τ ρ := by
    -- `h_σ • (τ ⊕ ρ) = (h_σ • τ) ⊖ (h_σ • 1) ⊕ (h_σ • ρ)`
    have hleft : ((evalEquiv H hreg).symm σ : Hol N).left = σ := by
      simpa [holAct] using holAct_evalEquiv_symm H hreg σ
    change ((evalEquiv H hreg).symm σ : Hol N).left *
        ((evalEquiv H hreg).symm σ : Hol N).right (τ * ρ) =
      ((evalEquiv H hreg).symm σ : Hol N).left *
          ((evalEquiv H hreg).symm σ : Hol N).right τ * σ⁻¹ *
        (((evalEquiv H hreg).symm σ : Hol N).left *
          ((evalEquiv H hreg).symm σ : Hol N).right ρ)
    rw [map_mul, hleft]
    simp [mul_assoc]

/-- For the regular subgroup of a brace, the transporter of `a` is `m_a`. -/
theorem transporter_toSubgroup (S : SkewBrace B) (a : B) :
    transporter S.toSubgroup (SkewBrace.isRegular_toSubgroup S) a = S.holEmbedding a := by
  let e := evalEquiv S.toSubgroup (SkewBrace.isRegular_toSubgroup S)
  let ha : S.toSubgroup := ⟨S.holEmbedding a, ⟨a, rfl⟩⟩
  have heq : e.symm a = ha := by
    apply e.injective
    -- `e (e.symm a) = a` and `e ha = m_a • 1 = a`
    rw [e.apply_symm_apply]
    change a = holAct (S.holEmbedding a) 1
    rw [SkewBrace.holAct_holEmbedding, SkewBrace.circ_one_add]
  exact congrArg Subtype.val heq

/-- Starting from a skew brace, forming the regular subgroup, and recovering a brace
returns the original circle operation. -/
theorem circOfRegular_toSubgroup (S : SkewBrace B) (a b : B) :
    circOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S) a b = S.circ a b := by
  simp [circOfRegular, transporter_toSubgroup, SkewBrace.holAct_holEmbedding]

/-- For the brace recovered from `H`, the embedding of `σ` is the transporter of `σ`. -/
theorem holEmbedding_braceOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) (σ : N) :
    (braceOfRegular H hreg).holEmbedding σ = transporter H hreg σ := by
  have hleft : (transporter H hreg σ).left = σ := by
    simpa [holAct, transporter] using holAct_evalEquiv_symm H hreg σ
  apply SemidirectProduct.ext
  · simp [SkewBrace.holEmbedding, hleft]
  · ext τ
    -- `λ_σ(τ) = ⊖σ ⊕ (h_σ • τ) = h_σ.right τ`
    have hcirc : (braceOfRegular H hreg).circ σ τ = holAct (transporter H hreg σ) τ := rfl
    calc
      (braceOfRegular H hreg).lambdaAut σ τ
          = σ⁻¹ * (braceOfRegular H hreg).circ σ τ := rfl
      _ = σ⁻¹ * holAct (transporter H hreg σ) τ := by rw [hcirc]
      _ = (transporter H hreg σ).right τ := by
            -- Rewrite `h_σ.left` to `σ`, leaving the transporter folded.
            rw [holAct, hleft, inv_mul_cancel_left]

/-- Starting from a skew brace, forming the regular subgroup, and recovering a brace
returns the original skew brace. -/
theorem braceOfRegular_toSubgroup (S : SkewBrace B) :
    braceOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S) = S := by
  have hcirc : (braceOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S)).circ = S.circ :=
    funext₂ (circOfRegular_toSubgroup S)
  have hone : (braceOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S)).circOne =
      S.circOne := by
    simp [braceOfRegular, SkewBrace.circOne_eq_one]
  have hinv : (braceOfRegular S.toSubgroup (SkewBrace.isRegular_toSubgroup S)).circInv =
      S.circInv := by
    funext a
    -- recovered inverse: `m_a⁻¹ • 1 = m_{a⁻¹} • 1 = a⁻¹`
    change holAct (transporter S.toSubgroup (SkewBrace.isRegular_toSubgroup S) a)⁻¹ 1 =
      S.circInv a
    rw [transporter_toSubgroup, ← SkewBrace.holEmbedding_circInv, SkewBrace.holAct_holEmbedding,
      SkewBrace.circ_one_add]
  -- Data fields determine the brace; the axioms are propositions.
  ext
  · exact congrFun (congrFun hcirc _) _
  · exact hone
  · exact congrFun hinv _

/-- The regular subgroup of the brace recovered from `H` is `H` itself. -/
theorem toSubgroup_braceOfRegular (H : Subgroup (Hol N)) (hreg : IsRegular H) :
    (braceOfRegular H hreg).toSubgroup = H := by
  ext h
  constructor
  · rintro ⟨σ, rfl⟩
    rw [holEmbedding_braceOfRegular]
    exact transporter_mem H hreg σ
  · intro hh
    refine ⟨holAct h 1, ?_⟩
    rw [holEmbedding_braceOfRegular]
    exact congrArg Subtype.val (evalEquiv_symm_holAct H hreg ⟨h, hh⟩)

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

/-- The embedding `a ↦ m_a`, as a homomorphism from `(B, ⊙)` into `Hol(B, ⊕)`. -/
noncomputable def SkewBrace.circHom (S : SkewBrace B) : CircElem S →* S.toSubgroup where
  toFun a := ⟨S.holEmbedding a.val, ⟨a.val, rfl⟩⟩
  map_one' := Subtype.ext S.holEmbedding_circOne
  map_mul' a b := Subtype.ext (S.holEmbedding_circ a.val b.val)

theorem SkewBrace.circHom_bijective (S : SkewBrace B) : Function.Bijective S.circHom := by
  constructor
  · intro a b h
    exact CircElem.ext (S.holEmbedding_injective (congrArg Subtype.val h))
  · intro h
    obtain ⟨a, ha⟩ := h.property
    exact ⟨⟨a⟩, Subtype.ext ha⟩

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
theorem map_one (f : BraceHom S T) : f.toFun 1 = 1 := by
  have h : f.toFun 1 * f.toFun 1 = f.toFun 1 := by
    rw [← f.map_mul', mul_one]
  exact mul_eq_left.mp h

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

/-- The unique element of `H` sending `1` to `σ` is the transporter of `σ`. -/
theorem transporter_eq_of_holAct (H : Subgroup (Hol N)) (hreg : IsRegular H)
    {h : Hol N} (hh : h ∈ H) {σ : N} (hact : holAct h 1 = σ) :
    transporter H hreg σ = h := by
  have : (evalEquiv H hreg).symm σ = ⟨h, hh⟩ := by
    apply (evalEquiv H hreg).injective
    simp [hact]
  exact congrArg Subtype.val this

/-- If `f` is a brace isomorphism, then `m_{f(a)}` is the conjugate of `m_a` by `f`. -/
theorem holEmbedding_braceIso {S T : SkewBrace B} (f : BraceIso S T) (a : B) :
    autConjHom f.toMulAut (S.holEmbedding a) = T.holEmbedding (f.toFun a) := by
  apply SemidirectProduct.ext
  · -- left: `f(a)`
    rw [autConjHom_apply]
    rfl
  · ext c
    -- `λ_{f(a)}(c) = f(λ_a(f⁻¹(c)))`
    change ((autConjHom f.toMulAut (S.holEmbedding a)).right) c =
      T.lambdaFun (f.toFun a) c
    rw [autConjHom_apply]
    simp only [MulAut.mul_apply, SkewBrace.holEmbedding_right, SkewBrace.lambdaAut_apply,
      SkewBrace.lambdaFun_apply]
    have hinv : f.toMulAut⁻¹ c = f.invFun c := by
      apply f.toMulAut.injective
      rw [MulAut.apply_inv_self, BraceIso.toMulAut_apply, f.right_inv]
    rw [hinv]
    -- `f(⊖a ⊕ (a ⊙ f⁻¹(c))) = ⊖f(a) ⊕ (f(a) ⊙ c)`
    change f.toMonoidHom (a⁻¹ * S.circ a (f.invFun c)) =
      (f.toFun a)⁻¹ * T.circ (f.toFun a) c
    rw [map_mul, map_inv]
    change (f.toFun a)⁻¹ * f.toFun (S.circ a (f.invFun c)) =
      (f.toFun a)⁻¹ * T.circ (f.toFun a) c
    rw [f.map_circ', f.right_inv]

/-- Isomorphic braces on the same additive group have `Aut`-conjugate regular subgroups. -/
theorem autConj_toSubgroup_of_braceIso {S T : SkewBrace B} (f : BraceIso S T) :
    AutConj B S.toSubgroup T.toSubgroup := by
  refine ⟨f.toMulAut, ?_⟩
  ext h
  constructor
  · intro hh
    obtain ⟨a, rfl⟩ := (SkewBrace.mem_toSubgroup T).mp hh
    refine (Subgroup.mem_map).mpr ⟨S.holEmbedding (f.invFun a), ⟨f.invFun a, rfl⟩, ?_⟩
    change autConjHom f.toMulAut (S.holEmbedding (f.invFun a)) = T.holEmbedding a
    rw [holEmbedding_braceIso, f.right_inv]
  · intro hh
    obtain ⟨k, hk, rfl⟩ := (Subgroup.mem_map).mp hh
    obtain ⟨a, rfl⟩ := (SkewBrace.mem_toSubgroup S).mp hk
    change autConjHom f.toMulAut (S.holEmbedding a) ∈ T.toSubgroup
    rw [holEmbedding_braceIso]
    exact ⟨f.toFun a, rfl⟩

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
      have h1 : holAct (transporter H hH σ) 1 = σ := holAct_evalEquiv_symm H hH σ
      rw [← map_one α, holAct_autConjHom, h1]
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

/-- Two skew braces on the same additive group are isomorphic if and only if their
regular subgroups are `Aut`-conjugate. -/
theorem nonempty_braceIso_iff_autConj_toSubgroup (S T : SkewBrace B) :
    Nonempty (BraceIso S T) ↔ AutConj B S.toSubgroup T.toSubgroup := by
  constructor
  · rintro ⟨f⟩
    exact autConj_toSubgroup_of_braceIso f
  · intro hconj
    obtain ⟨f⟩ := (autConj_iff_nonempty_braceIso S.toSubgroup T.toSubgroup
      S.isRegular_toSubgroup T.isRegular_toSubgroup).mp hconj
    -- The recovered braces are the original braces.
    rw [← braceOfRegular_toSubgroup S, ← braceOfRegular_toSubgroup T]
    exact ⟨f⟩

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

/-- Any skew brace on a group `B` isomorphic to `N` is isomorphic to a skew brace on `N`.
Together with `eTilde_eq_card_braceIsoClasses`, this extends the count to braces whose
additive group is only isomorphic to `N`. -/
theorem exists_braceIso_of_mulEquiv (S : SkewBrace B) (e : B ≃* N) :
    ∃ T : SkewBrace N, Nonempty (BraceIso S T) :=
  ⟨S.transport e, ⟨{
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := e.map_mul
    map_circ' := fun a b => by simp [SkewBrace.transport]
  }⟩⟩

end SkewBraces
