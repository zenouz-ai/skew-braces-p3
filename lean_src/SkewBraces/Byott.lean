import SkewBraces.Brace

/-!
# Group-theoretic Byott formula

Regular embeddings `β : G →* Hol N`, their count `|Aut G| * e'(G, N)`, the free
conjugation action of `Aut N` on regular embeddings, and the resulting orbit
interpretation and integrality of `hgsCount G N`. Also `hgsCount N N = e'(N, N)`,
vanishing of the three counts when `RegSub G N` is empty, and the computation of
`eTilde` from a parametrization of regular subgroups.

Scope: this file proves only the group-theoretic counting identity. Identifying
`hgsCount G N` with Hopf–Galois structures on a Galois field extension also
requires the Greither–Pareigis and Byott correspondences, which are not
formalised here.
-/

namespace SkewBraces

/-- Regular embeddings of `G` into `Hol N`: injective homomorphisms `β : G →* Hol N`
whose range is a regular subgroup of `Hol N`. -/
def RegEmb (G N : Type*) [Group G] [Group N] : Type _ :=
  {β : G →* Hol N // Function.Injective β ∧ IsRegular β.range}

/-- A regular embedding `β : G →* Hol N` induces an isomorphism `G ≃* β.range`. -/
noncomputable def RegEmb.rangeEquiv {G N : Type*} [Group G] [Group N] (β : RegEmb G N) :
    G ≃* β.val.range :=
  MulEquiv.ofBijective β.val.rangeRestrict
    ⟨fun _ _ h => β.property.1 (congrArg Subtype.val h),
      fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

/-- The range of a regular embedding belongs to `RegSub G N`. -/
def RegEmb.toRegSub {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    (β : RegEmb G N) : RegSub G N :=
  ⟨β.val.range, β.property.2, ⟨β.rangeEquiv.symm⟩⟩

/-- For a fixed regular subgroup `H ∈ RegSub G N`, regular embeddings with range `H`
correspond bijectively to `Aut G`. -/
noncomputable def regEmbFiberEquivAut {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    (H : RegSub G N) :
    {β : RegEmb G N // β.toRegSub = H} ≃ MulAut G :=
  let eH : H.val ≃* G := Classical.choice H.property.2
  { toFun := fun ⟨β, hβ⟩ =>
      (β.rangeEquiv.trans (MulEquiv.subgroupCongr (congrArg Subtype.val hβ))).trans eH
    invFun := fun γ =>
      let f : G →* Hol N := H.val.subtype.comp (γ.trans eH.symm).toMonoidHom
      have hinj : Function.Injective f :=
        Subtype.val_injective.comp (γ.trans eH.symm).injective
      have hrange : f.range = H.val := by
        ext h
        constructor
        · rintro ⟨g, rfl⟩
          exact (γ.trans eH.symm g).property
        · intro hh
          refine ⟨γ.symm (eH ⟨h, hh⟩), ?_⟩
          simp [f]
      ⟨⟨f, hinj, by simpa [hrange] using H.property.1⟩, Subtype.ext hrange⟩
    left_inv := fun ⟨β, hβ⟩ => by
      apply Subtype.ext
      apply Subtype.ext
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val
        (eH.symm_apply_apply ⟨β.val g, (congrArg Subtype.val hβ) ▸ ⟨g, rfl⟩⟩)
    right_inv := fun γ => by
      ext g
      exact eH.apply_symm_apply (γ g) }

/-- The number of regular embeddings `G →* Hol N` is `|Aut G| * e'(G, N)`. -/
theorem card_regEmb (G N : Type*) [Group G] [Finite G] [Group N] [Finite N] :
    Nat.card (RegEmb G N) = Nat.card (MulAut G) * ePrime G N := by
  have e : RegEmb G N ≃ RegSub G N × MulAut G :=
    (Equiv.sigmaFiberEquiv (RegEmb.toRegSub (G := G) (N := N))).symm.trans
      ((Equiv.sigmaCongrRight regEmbFiberEquivAut).trans (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]
  rfl

/-! ### Free conjugation action of `Aut N` on regular embeddings -/

theorem autConjHom_one {N : Type*} [Group N] :
    autConjHom (1 : MulAut N) = MonoidHom.id (Hol N) := by
  ext h <;> simp [autConjHom]

theorem autConjHom_mul {N : Type*} [Group N] (α₁ α₂ : MulAut N) :
    autConjHom (α₁ * α₂) = (autConjHom α₁).comp (autConjHom α₂) := by
  ext h <;> simp [autConjHom]

theorem autConjHom_injective {N : Type*} [Group N] (α : MulAut N) :
    Function.Injective (autConjHom α) :=
  (MulAut.conj (SemidirectProduct.inr α : Hol N)).injective

/-- Conjugating a regular subgroup of `Hol N` by an element of `Aut N` preserves regularity. -/
theorem isRegular_map_autConjHom {N : Type*} [Group N] (α : MulAut N)
    {H : Subgroup (Hol N)} (hH : IsRegular H) :
    IsRegular (H.map (autConjHom α)) := by
  intro σ τ
  obtain ⟨h, hh, huniq⟩ := hH (α⁻¹ σ) (α⁻¹ τ)
  refine ⟨⟨autConjHom α h, Subgroup.mem_map_of_mem _ h.property⟩, ?_, ?_⟩
  · change holAct (autConjHom α h) σ = τ
    have hσ : α (α⁻¹ σ) = σ := by simp
    have hτ : α (α⁻¹ τ) = τ := by simp
    rw [← hσ, holAct_autConjHom, hh, hτ]
  · intro k hk
    obtain ⟨h', hh', hk'⟩ := Subgroup.mem_map.mp k.property
    have hh'act : holAct h' (α⁻¹ σ) = α⁻¹ τ := by
      apply α.injective
      have hσ : α (α⁻¹ σ) = σ := by simp
      have hτ : α (α⁻¹ τ) = τ := by simp
      rw [← holAct_autConjHom, hk', hσ, hτ]
      exact hk
    have heq : h' = h := congrArg Subtype.val (huniq ⟨h', hh'⟩ hh'act)
    apply Subtype.ext
    change (k : Hol N) = autConjHom α h
    rw [← hk', heq]

/-- `Aut N` acts on regular embeddings `G →* Hol N` by post-composing with
`autConjHom α` (conjugation by `[1, α]` in `Hol N`). -/
instance instMulActionAutRegEmb (G N : Type*) [Group G] [Group N] :
    MulAction (MulAut N) (RegEmb G N) where
  smul α β :=
    ⟨(autConjHom α).comp β.val,
      (autConjHom_injective α).comp β.property.1,
      by rw [MonoidHom.range_comp]; exact isRegular_map_autConjHom α β.property.2⟩
  one_smul β := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    change autConjHom 1 (β.val g) = β.val g
    simp [autConjHom_one]
  mul_smul α₁ α₂ β := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    change autConjHom (α₁ * α₂) (β.val g) = autConjHom α₁ (autConjHom α₂ (β.val g))
    simp [autConjHom_mul]

/-- The conjugation action of `Aut N` on `RegEmb G N` is free (every stabiliser is trivial;
equivalently `IsCancelSMul (MulAut N) (RegEmb G N)`). -/
instance instIsCancelSMulAutRegEmb (G N : Type*) [Group G] [Group N] :
    IsCancelSMul (MulAut N) (RegEmb G N) where
  right_cancel' α₁ α₂ β h := by
    ext σ
    obtain ⟨k, hk, -⟩ := β.property.2 1 σ
    obtain ⟨g, hg⟩ := k.property
    have hact : holAct (β.val g) 1 = σ := by
      rw [hg]
      exact hk
    have hβg : autConjHom α₁ (β.val g) = autConjHom α₂ (β.val g) :=
      congrArg (fun γ : RegEmb G N => γ.val g) h
    calc
      α₁ σ = α₁ (holAct (β.val g) 1) := by rw [hact]
      _ = holAct (autConjHom α₁ (β.val g)) (α₁ 1) := (holAct_autConjHom α₁ (β.val g) 1).symm
      _ = holAct (autConjHom α₂ (β.val g)) (α₂ 1) := by rw [hβg, map_one, map_one]
      _ = α₂ (holAct (β.val g) 1) := holAct_autConjHom α₂ (β.val g) 1
      _ = α₂ σ := by rw [hact]

/-- Equivalently, the stabiliser of every regular embedding under `Aut N` is trivial. -/
theorem stabilizer_regEmb_eq_bot (G N : Type*) [Group G] [Group N] (β : RegEmb G N) :
    MulAction.stabilizer (MulAut N) β = ⊥ :=
  IsCancelSMul.stabilizer_eq_bot β

/-! ### Group-theoretic Byott formula and integrality of `hgsCount` -/

/-- Because `Aut N` acts freely on `RegEmb G N`, the set of regular embeddings decomposes as
`orbits × Aut N`. -/
noncomputable def regEmbEquivOrbitsProdAut (G N : Type*) [Group G] [Group N] :
    RegEmb G N ≃ MulAction.orbitRel.Quotient (MulAut N) (RegEmb G N) × MulAut N :=
  (MulAction.selfEquivSigmaOrbits (MulAut N) (RegEmb G N)).trans
    ((Equiv.sigmaCongrRight fun ω =>
      (Equiv.ofBijective
        (fun α : MulAut N => (⟨α • ω.out, ⟨α, rfl⟩⟩ : MulAction.orbit (MulAut N) ω.out))
        ⟨fun _ _ h => IsCancelSMul.right_cancel' _ _ ω.out (congrArg Subtype.val h),
          fun y => let ⟨α, hα⟩ := y.property; ⟨α, Subtype.ext hα⟩⟩).symm).trans
      (Equiv.sigmaEquivProd _ _))

/-- The natural-number identity underlying Byott's formula:
`|Aut N| * |orbits| = |Aut G| * e'(G, N)`. -/
theorem card_aut_mul_card_regEmb_orbits (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N] :
    Nat.card (MulAut N) * Nat.card (MulAction.orbitRel.Quotient (MulAut N) (RegEmb G N)) =
      Nat.card (MulAut G) * ePrime G N := by
  rw [← card_regEmb G N, Nat.card_congr (regEmbEquivOrbitsProdAut G N), Nat.card_prod, mul_comm]

/-- Group-theoretic Byott formula: `hgsCount G N` equals the number of `Aut N`-orbits
of regular embeddings `G →* Hol N` (as an equality in `ℚ`). -/
theorem hgsCount_eq_card_regEmb_orbits (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N] :
    hgsCount G N = (Nat.card (MulAction.orbitRel.Quotient (MulAut N) (RegEmb G N)) : ℚ) := by
  have hpos : (Nat.card (MulAut N) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := MulAut N)).ne'
  have hmul : (Nat.card (MulAut G) : ℚ) * (ePrime G N : ℚ) =
      (Nat.card (MulAut N) : ℚ) *
        (Nat.card (MulAction.orbitRel.Quotient (MulAut N) (RegEmb G N)) : ℚ) := by
    exact_mod_cast (card_aut_mul_card_regEmb_orbits G N).symm
  unfold hgsCount
  rw [div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ hpos]

/-- In particular, `hgsCount G N` is a natural number. -/
theorem exists_nat_hgsCount (G N : Type*) [Group G] [Finite G] [Group N] [Finite N] :
    ∃ n : ℕ, hgsCount G N = n :=
  ⟨Nat.card (MulAction.orbitRel.Quotient (MulAut N) (RegEmb G N)),
    hgsCount_eq_card_regEmb_orbits G N⟩

/-- When `G = N`, Byott's automorphism ratio cancels: `hgsCount N N = e'(N, N)`. -/
theorem hgsCount_self (N : Type*) [Group N] [Finite N] :
    hgsCount N N = (ePrime N N : ℚ) := by
  have hpos : (Nat.card (MulAut N) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := MulAut N)).ne'
  rw [hgsCount, div_self hpos, one_mul]

/-- If there are no regular subgroups of `Hol N` isomorphic to `G`, then `e'(G,N) = 0`. -/
theorem ePrime_eq_zero_of_isEmpty {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    (h : IsEmpty (RegSub G N)) : ePrime G N = 0 := by
  simp [ePrime]

/-- If there are no regular subgroups of `Hol N` isomorphic to `G`, then `ẽ(G,N) = 0`. -/
theorem eTilde_eq_zero_of_isEmpty {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    (h : IsEmpty (RegSub G N)) : eTilde G N = 0 := by
  simp [eTilde]

/-- If there are no regular subgroups of `Hol N` isomorphic to `G`, then `e(G,N) = 0`. -/
theorem hgsCount_eq_zero_of_isEmpty {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    (h : IsEmpty (RegSub G N)) : hgsCount G N = 0 := by
  simp [hgsCount, ePrime_eq_zero_of_isEmpty h]

/-- `ẽ(G,N)` equals `|I|` when `inv` labels the `Aut N`-classes of a listing `P`. -/
theorem eTilde_eq_card_of_param {G N P I : Type*} [Group G] [Finite G] [Group N] [Finite N]
    (f : P ≃ RegSub G N) (inv : P → I) (hsurj : Function.Surjective inv)
    (hiff : ∀ a b, AutConj N (f a).val (f b).val ↔ inv a = inv b) : eTilde G N = Nat.card I := by
  let eQuot : Quot (fun a b : P => inv a = inv b) ≃
      Quot (fun H K : RegSub G N => AutConj N H.val K.val) :=
    Quot.congr f fun a b => (hiff a b).symm
  let eI : Quot (fun a b : P => inv a = inv b) ≃ I :=
    Equiv.ofBijective (Quot.lift inv fun _ _ h => h)
      ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ h => Quot.sound h,
        fun i => let ⟨c, hc⟩ := hsurj i; ⟨Quot.mk _ c, hc⟩⟩
  rw [eTilde, ← Nat.card_congr eQuot, Nat.card_congr eI]

end SkewBraces
