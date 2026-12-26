import Mathlib

/-!
# Skew braces, holomorphs and regular subgroups

Definitions, the proof that `holAct` is a left action of `Hol N` on `N`, the
characterisation of regular subgroups by evaluation at the identity, and the
finite-group criteria for regularity. All groups in this project are finite.

Conventions follow the thesis (Chapter 2):
* `Hol N = N ⋊ Aut N`, with `[η, α] • σ = η * α σ`.
* `ePrime G N` = e'(G,N): regular subgroups of `Hol N` isomorphic to `G`.
* `eTilde G N` = ẽ(G,N): `Aut N`-conjugacy classes of such subgroups
  (= G-skew braces of type N up to isomorphism, by Guarnieri–Vendramin).
* `hgsCount G N` = e(G,N) = |Aut G| / |Aut N| · e'(G,N) (Byott).
-/

namespace SkewBraces

/-- A left skew brace on `B`. The additive group `(B, ⊕)` is the given `Group B`
(written multiplicatively in Lean); `circ` is the second group law `⊙`. -/
@[ext]
structure SkewBrace (B : Type*) [Group B] where
  circ : B → B → B
  circOne : B
  circInv : B → B
  circ_assoc : ∀ a b c, circ (circ a b) c = circ a (circ b c)
  one_circ : ∀ a, circ circOne a = a
  circ_one : ∀ a, circ a circOne = a
  inv_circ : ∀ a, circ (circInv a) a = circOne
  /-- The skew brace identity `a ⊙ (b ⊕ c) = (a ⊙ b) ⊖ a ⊕ (a ⊙ c)`. -/
  brace : ∀ a b c, circ a (b * c) = circ a b * a⁻¹ * circ a c

/-- The holomorph `Hol(N) = N ⋊ Aut(N)`. -/
abbrev Hol (N : Type*) [Group N] := N ⋊[MonoidHom.id (MulAut N)] MulAut N

variable {N : Type*} [Group N]

/-- The action of the holomorph on `N`: `[η, α] • σ = η * α σ`. -/
def holAct (h : Hol N) (σ : N) : N := h.left * h.right σ

/-- For abelian `N`, the left component of `[η, α]^k` is `∏_{i < k} α^i(η)`. -/
theorem hol_pow_left {N : Type*} [CommGroup N] (h : Hol N) (k : ℕ) :
    (h ^ k).left = ∏ i ∈ Finset.range k, (h.right ^ i) h.left := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, SemidirectProduct.mul_left, ih, Finset.prod_range_succ]
    rw [show (h ^ k).right = h.right ^ k from map_pow SemidirectProduct.rightHom h k]
    simp

/-- The identity of `Hol N` acts trivially: `[1, id] • σ = σ`. -/
@[simp]
theorem holAct_one (σ : N) : holAct 1 σ = σ := by
  simp [holAct]

/-- `holAct` respects multiplication, so it is a left action of `Hol N` on `N`.
On paper: `[η₁, α] [η₂, β] = [η₁ * α η₂, α β]`, and `η₁ * α η₂ * α (β σ) = η₁ * α (η₂ * β σ)`. -/
theorem holAct_mul (g h : Hol N) (σ : N) : holAct (g * h) σ = holAct g (holAct h σ) := by
  simp [holAct, mul_assoc]

/-- A subgroup of `Hol N` is regular if it acts simply transitively on `N`. -/
def IsRegular (H : Subgroup (Hol N)) : Prop :=
  ∀ σ τ : N, ∃! h : H, holAct (h : Hol N) σ = τ

/-- `H` is regular exactly when evaluation at the identity, `h ↦ h • 1`, is a bijection `H → N`.
On paper: if `a • 1 = σ` and `b • 1 = τ`, then `b a⁻¹` is the unique element of `H` taking
`σ` to `τ`. -/
theorem isRegular_iff_bijective (H : Subgroup (Hol N)) :
    IsRegular H ↔ Function.Bijective (fun h : H => holAct (h : Hol N) 1) := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · -- Regular means a unique `h` for every `σ` and `τ`. Take `σ = 1`.
    intro hreg τ
    exact hreg 1 τ
  · intro hbij σ τ
    -- Choose `a • 1 = σ` and `b • 1 = τ`, where `b` is the only such element.
    obtain ⟨a, ha, -⟩ := hbij σ
    obtain ⟨b, hb, hb_unique⟩ := hbij τ
    -- `h • σ = (h a) • 1` for every `h` in `H`.
    have key (h : H) : holAct (h : Hol N) σ = holAct ((h * a : H) : Hol N) 1 := by
      rw [← ha, Subgroup.coe_mul, holAct_mul]
    refine ⟨b * a⁻¹, ?_, ?_⟩
    · -- Existence: `(b a⁻¹) • σ = (b a⁻¹ a) • 1 = b • 1 = τ`.
      change holAct ((b * a⁻¹ : H) : Hol N) σ = τ
      rw [key, inv_mul_cancel_right]
      exact hb
    · -- Uniqueness: if `h • σ = τ`, then `(h a) • 1 = τ`, so `h a = b`.
      intro h hh
      exact eq_mul_inv_of_mul_eq (hb_unique (h * a) ((key h).symm.trans hh))

variable [Finite N]

/-- If `N` is finite then `Hol N = N ⋊ Aut N` is finite. -/
instance instFiniteHol : Finite (Hol N) :=
  Finite.of_equiv (N × MulAut N) SemidirectProduct.equivProd.symm

omit [Finite N] in
/-- A regular subgroup of `Hol N` has the same cardinality as `N`.
On paper: `isRegular_iff_bijective` says that evaluation at `1` is a bijection
`H → N`, so the two sets have the same cardinality. -/
theorem card_eq_of_isRegular {H : Subgroup (Hol N)} (hreg : IsRegular H) :
    Nat.card H = Nat.card N :=
  Nat.card_eq_of_bijective _ ((isRegular_iff_bijective H).mp hreg)

/-- `H` acts freely on `N` if every stabiliser is trivial. -/
def ActsFreely (H : Subgroup (Hol N)) : Prop :=
  ∀ (σ : N) (h : H), holAct (h : Hol N) σ = σ → h = 1

omit [Finite N] in
/-- A regular subgroup acts freely: the unique element sending `σ` to `σ` is the identity. -/
theorem actsFreely_of_isRegular {H : Subgroup (Hol N)} (hreg : IsRegular H) : ActsFreely H := by
  intro σ h hh
  exact (hreg σ σ).unique hh (by simp)

omit [Finite N] in
/-- If `H` acts freely, evaluation at `1` is injective.
On paper: `h • 1 = k • 1` if and only if `(k⁻¹ h) • 1 = 1`. -/
theorem injective_eval_of_actsFreely {H : Subgroup (Hol N)} (hfree : ActsFreely H) :
    Function.Injective (fun h : H => holAct (h : Hol N) 1) := by
  intro h k heq
  -- `(k⁻¹ h) • 1 = k⁻¹ • (h • 1) = k⁻¹ • (k • 1) = 1`.
  change holAct (h : Hol N) 1 = holAct (k : Hol N) 1 at heq
  have hstab : holAct ((k⁻¹ * h : H) : Hol N) 1 = 1 := by
    rw [Subgroup.coe_mul, holAct_mul, heq, ← holAct_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, holAct_one]
  exact (eq_of_inv_mul_eq_one (hfree 1 _ hstab)).symm

/-- For finite `N`, `H` is regular if and only if `|H| = |N|` and `H` acts freely.
This is the criterion used in the thesis classification. -/
theorem isRegular_iff_card_eq_and_actsFreely (H : Subgroup (Hol N)) :
    IsRegular H ↔ Nat.card H = Nat.card N ∧ ActsFreely H := by
  constructor
  · intro hreg
    exact ⟨card_eq_of_isRegular hreg, actsFreely_of_isRegular hreg⟩
  · intro ⟨hcard, hfree⟩
    rw [isRegular_iff_bijective]
    exact (Nat.bijective_iff_injective_and_card _).mpr
      ⟨injective_eval_of_actsFreely hfree, hcard⟩

/-- Regular subgroups of `Hol N` isomorphic to `G`. -/
def RegSub (G N : Type*) [Group G] [Finite G] [Group N] [Finite N] : Type _ :=
  {H : Subgroup (Hol N) // IsRegular H ∧ Nonempty (H ≃* G)}

/-- Two subgroups are related if one is the conjugate of the other by an element of `Aut N`. -/
def AutConj (N : Type*) [Group N] (H K : Subgroup (Hol N)) : Prop :=
  ∃ α : MulAut N, K = H.map (MulAut.conj (SemidirectProduct.inr α : Hol N)).toMonoidHom

/-- e'(G,N). -/
noncomputable def ePrime (G N : Type*) [Group G] [Finite G] [Group N] [Finite N] : ℕ :=
  Nat.card (RegSub G N)

/-- ẽ(G,N): number of `Aut N`-classes of regular subgroups of `Hol N` isomorphic to `G`. -/
noncomputable def eTilde (G N : Type*) [Group G] [Finite G] [Group N] [Finite N] : ℕ :=
  Nat.card (Quot (fun H K : RegSub G N => AutConj N H.val K.val))

/-- e(G,N) via Byott's formula. -/
noncomputable def hgsCount (G N : Type*) [Group G] [Finite G] [Group N] [Finite N] : ℚ :=
  (Nat.card (MulAut G) : ℚ) / Nat.card (MulAut N) * ePrime G N

-- Proved in `Brace.lean`: the lambda map, the two inverse
-- constructions, `Aut N`-conjugacy equivalent to brace isomorphism, and
-- `eTilde_eq_card_braceIsoClasses`.

end SkewBraces
