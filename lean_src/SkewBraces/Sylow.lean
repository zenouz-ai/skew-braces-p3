import SkewBraces.Byott

/-!
# Sylow reduction for regular subgroups of `Hol N`

When `N` is a finite `p`-group and `P` is a Sylow `p`-subgroup of `Aut N`,
the subgroup `N ⋊ P ≤ Hol N` is a Sylow `p`-subgroup of `Hol N`. Every
`p`-subgroup of `Hol N`—and in particular every regular subgroup—is
`Aut N`-conjugate to a subgroup of `N ⋊ P`. Consequently `eTilde G N` can be
computed from regular subgroups inside `N ⋊ P` up to full `Aut N`-conjugacy
(accounting for fusion under `Aut N`). When `P` is normal in `Aut N` (for
instance when `Aut N` is abelian), every regular subgroup already lies in
`N ⋊ P`.
-/

namespace SkewBraces

section HolSubgroup

variable {N : Type*} [Group N]

/-- The subgroup `N ⋊ P` of `Hol N = N ⋊ Aut N`, consisting of `[η, α]` with `α ∈ P`. -/
def holSubgroup (P : Subgroup (MulAut N)) : Subgroup (Hol N) :=
  P.comap SemidirectProduct.rightHom

@[simp]
theorem mem_holSubgroup {P : Subgroup (MulAut N)} {h : Hol N} :
    h ∈ holSubgroup P ↔ h.right ∈ P :=
  Iff.rfl

theorem inl_mem_holSubgroup (P : Subgroup (MulAut N)) (η : N) :
    (SemidirectProduct.inl η : Hol N) ∈ holSubgroup P := by
  simp [holSubgroup]

/-- As a type, `N ⋊ P` is equivalent to `N × P`. -/
def holSubgroupEquivProd (P : Subgroup (MulAut N)) : holSubgroup P ≃ N × P where
  toFun h := (h.val.left, ⟨h.val.right, h.property⟩)
  invFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩
  left_inv h := by
    apply Subtype.ext
    apply SemidirectProduct.ext <;> rfl
  right_inv x := by
    ext <;> rfl

theorem card_holSubgroup (P : Subgroup (MulAut N)) :
    Nat.card (holSubgroup P) = Nat.card N * Nat.card P := by
  rw [Nat.card_congr (holSubgroupEquivProd P), Nat.card_prod]

theorem card_hol [Finite N] :
    Nat.card (Hol N) = Nat.card N * Nat.card (MulAut N) := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]

/-- Every element `[η, α]` of `Hol N` factors as `[η, 1] * [1, α]`. -/
theorem hol_eq_inl_mul_inr (g : Hol N) :
    g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by
  apply SemidirectProduct.ext <;> simp

end HolSubgroup

section Equivalence

variable {N : Type*} [Group N]

/-- `AutConj N` is an equivalence relation on subgroups of `Hol N`. -/
theorem equivalence_autConj : Equivalence (AutConj N) := by
  refine ⟨fun H => ⟨1, ?_⟩, ?_, ?_⟩
  · change H = H.map (autConjHom 1)
    simp [autConjHom_one]
  · rintro H K ⟨α, rfl⟩
    refine ⟨α⁻¹, ?_⟩
    change H = (H.map (autConjHom α)).map (autConjHom α⁻¹)
    rw [Subgroup.map_map, ← autConjHom_mul, inv_mul_cancel, autConjHom_one, Subgroup.map_id]
  · rintro H K L ⟨α, rfl⟩ ⟨β, rfl⟩
    refine ⟨β * α, ?_⟩
    change (H.map (autConjHom α)).map (autConjHom β) = H.map (autConjHom (β * α))
    rw [Subgroup.map_map, ← autConjHom_mul]

end Equivalence

section SylowReduction

open scoped Pointwise

variable {N : Type*} [Group N] [Finite N] {p : ℕ} [Fact p.Prime]

/-- If `N` is a finite `p`-group and `P` is a Sylow `p`-subgroup of `Aut N`, then
`N ⋊ P` is a Sylow `p`-subgroup of `Hol N`. -/
noncomputable def holSylow (hN : IsPGroup p N) (P : Sylow p (MulAut N)) :
    Sylow p (Hol N) :=
  Sylow.ofCard (holSubgroup P.toSubgroup) <| by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := N)).mp hN
    have hp : p.Prime := Fact.out
    have hP : Nat.card P.toSubgroup = p ^ (Nat.card (MulAut N)).factorization p :=
      Sylow.card_eq_multiplicity P
    have hNpos : Nat.card N ≠ 0 := (Nat.card_pos (α := N)).ne'
    have hApos : Nat.card (MulAut N) ≠ 0 := (Nat.card_pos (α := MulAut N)).ne'
    rw [card_holSubgroup, card_hol, hk, hP, ← pow_add,
      Nat.factorization_mul (hk ▸ hNpos) hApos, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same]

/-- Every `p`-subgroup of `Hol N` is `Aut N`-conjugate to a subgroup of `N ⋊ P`. -/
theorem exists_autConj_le_holSubgroup_of_isPGroup (hN : IsPGroup p N)
    (P : Sylow p (MulAut N)) {H : Subgroup (Hol N)} (hH : IsPGroup p H) :
    ∃ α : MulAut N, H.map (autConjHom α) ≤ holSubgroup P.toSubgroup := by
  obtain ⟨Q, hHQ⟩ := hH.exists_le_sylow
  have : MulAction.IsPretransitive (Hol N) (Sylow p (Hol N)) :=
    Sylow.isPretransitive_of_finite
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Hol N) Q (holSylow hN P)
  refine ⟨g.right, ?_⟩
  intro k hk
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hk
  have hQmem : MulAut.conj g h ∈ holSubgroup P.toSubgroup := by
    have h1 : MulAut.conj g h ∈ ((g • Q : Sylow p (Hol N)) : Set (Hol N)) := by
      rw [Sylow.coe_smul]
      exact Set.smul_mem_smul_set (hHQ hh)
    rw [hg] at h1
    exact h1
  have hfac : autConjHom g.right h =
      (SemidirectProduct.inl g.left)⁻¹ * MulAut.conj g h * SemidirectProduct.inl g.left := by
    have hgfac := hol_eq_inl_mul_inr g
    change SemidirectProduct.inr g.right * h * (SemidirectProduct.inr g.right)⁻¹ =
      (SemidirectProduct.inl g.left)⁻¹ * (g * h * g⁻¹) * SemidirectProduct.inl g.left
    generalize g.left = a at hgfac ⊢
    generalize g.right = b at hgfac ⊢
    subst hgfac
    group
  rw [hfac]
  have hinl : (SemidirectProduct.inl g.left : Hol N) ∈ holSubgroup P.toSubgroup :=
    inl_mem_holSubgroup P.toSubgroup g.left
  exact (holSubgroup P.toSubgroup).mul_mem
    ((holSubgroup P.toSubgroup).mul_mem ((holSubgroup P.toSubgroup).inv_mem hinl) hQmem) hinl

/-- A regular subgroup of `Hol N` is a `p`-group whenever `N` is a finite `p`-group. -/
theorem isPGroup_of_isRegular (hN : IsPGroup p N) {H : Subgroup (Hol N)} (hreg : IsRegular H) :
    IsPGroup p H := by
  rw [IsPGroup.iff_card, card_eq_of_isRegular hreg]
  exact (IsPGroup.iff_card (p := p) (G := N)).mp hN

/-- Sylow reduction: for a finite `p`-group `N` and a Sylow `p`-subgroup `P ≤ Aut N`,
every regular subgroup of `Hol N` is `Aut N`-conjugate to one inside `N ⋊ P`. -/
theorem exists_autConj_le_holSubgroup (hN : IsPGroup p N) (P : Sylow p (MulAut N))
    {H : Subgroup (Hol N)} (hreg : IsRegular H) :
    ∃ α : MulAut N, H.map (autConjHom α) ≤ holSubgroup P.toSubgroup :=
  exists_autConj_le_holSubgroup_of_isPGroup hN P (isPGroup_of_isRegular hN hreg)

/-- If the Sylow `p`-subgroup `P` is normal in `Aut N` (for instance, when `Aut N` is abelian),
then every regular subgroup of `Hol N` is already contained in `N ⋊ P`. -/
theorem le_holSubgroup_of_normal (hN : IsPGroup p N) (P : Sylow p (MulAut N))
    (hP : P.toSubgroup.Normal) {H : Subgroup (Hol N)} (hreg : IsRegular H) :
    H ≤ holSubgroup P.toSubgroup := by
  obtain ⟨α, hα⟩ := exists_autConj_le_holSubgroup hN P hreg
  intro h hh
  have hmem : autConjHom α h ∈ holSubgroup P.toSubgroup :=
    hα (Subgroup.mem_map_of_mem _ hh)
  rw [mem_holSubgroup, autConjHom_apply] at hmem
  change h.right ∈ P.toSubgroup
  have hconj := hP.conj_mem' (α * h.right * α⁻¹) hmem α
  simpa [mul_assoc] using hconj

/-- Regular subgroups of `Hol N` isomorphic to `G` that lie inside `N ⋊ P`. -/
def RegSubIn (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]
    (P : Subgroup (MulAut N)) : Type _ :=
  {H : RegSub G N // H.val ≤ holSubgroup P}

private theorem eqvGen_autConj {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    {H K : RegSub G N}
    (h : Relation.EqvGen (fun H K : RegSub G N => AutConj N H.val K.val) H K) :
    AutConj N H.val K.val := by
  induction h with
  | rel _ _ h => exact h
  | refl _ => exact equivalence_autConj.refl _
  | symm _ _ _ ih => exact equivalence_autConj.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact equivalence_autConj.trans ih1 ih2

/-- Regular subgroups inside `N ⋊ P` up to full `Aut N`-conjugacy are in bijection with all
`Aut N`-classes of regular subgroups of `Hol N`. This accounts for fusion under `Aut N`. -/
noncomputable def regSubInQuotEquiv (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]
    {p : ℕ} [Fact p.Prime] (hN : IsPGroup p N) (P : Sylow p (MulAut N)) :
    Quot (fun H K : RegSubIn G N P.toSubgroup => AutConj N H.val.val K.val.val) ≃
      Quot (fun H K : RegSub G N => AutConj N H.val K.val) :=
  Equiv.ofBijective
    (Quot.lift (fun H : RegSubIn G N P.toSubgroup => Quot.mk _ H.val)
      fun _ _ h => Quot.sound h)
    ⟨by
      intro a b
      refine Quot.inductionOn a fun H => Quot.inductionOn b fun K hab => ?_
      exact Quot.sound (eqvGen_autConj (Quot.eq.mp hab)),
    by
      intro q
      refine Quot.inductionOn q ?_
      intro H
      obtain ⟨α, hα⟩ := exists_autConj_le_holSubgroup hN P H.property.1
      let K : Subgroup (Hol N) := H.val.map (autConjHom α)
      have hKreg : IsRegular K := isRegular_map_autConjHom α H.property.1
      have hKiso : Nonempty (K ≃* G) := by
        obtain ⟨e⟩ := H.property.2
        let f : H.val ≃* K :=
          MulEquiv.ofBijective
            ((autConjHom α).subgroupMap H.val)
            ⟨fun x y hxy => Subtype.ext (autConjHom_injective α (congrArg Subtype.val hxy)),
              fun ⟨_, h, hh, rfl⟩ => ⟨⟨h, hh⟩, rfl⟩⟩
        exact ⟨f.symm.trans e⟩
      refine ⟨Quot.mk _ ⟨⟨K, hKreg, hKiso⟩, hα⟩, ?_⟩
      symm
      exact Quot.sound ⟨α, rfl⟩⟩

/-- Sylow reduction for `ẽ(G, N)`: `eTilde G N` equals the number of `Aut N`-conjugacy classes
of regular subgroups isomorphic to `G` lying inside `N ⋊ P`. -/
theorem eTilde_eq_card_regSubIn (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]
    {p : ℕ} [Fact p.Prime] (hN : IsPGroup p N) (P : Sylow p (MulAut N)) :
    eTilde G N =
      Nat.card (Quot (fun H K : RegSubIn G N P.toSubgroup => AutConj N H.val.val K.val.val)) :=
  (Nat.card_congr (regSubInQuotEquiv G N hN P)).symm

/-- When the Sylow `p`-subgroup `P ≤ Aut N` is normal, `ePrime G N` counts regular subgroups
inside `N ⋊ P`. -/
theorem ePrime_eq_card_regSubIn_of_normal (G N : Type*)
    [Group G] [Finite G] [Group N] [Finite N]
    {p : ℕ} [Fact p.Prime] (hN : IsPGroup p N) (P : Sylow p (MulAut N))
    (hP : P.toSubgroup.Normal) :
    ePrime G N = Nat.card (RegSubIn G N P.toSubgroup) := by
  refine Nat.card_congr
    { toFun := fun H => ⟨H, le_holSubgroup_of_normal hN P hP H.property.1⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end SylowReduction

end SkewBraces
