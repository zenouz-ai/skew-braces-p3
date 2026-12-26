import SkewBraces.Transport

set_option linter.style.header false

/-!
# Invariance of the counts under isomorphism

The numbers `e'(G, N)`, `ẽ(G, N)` and `e(G, N)` depend only on the isomorphism types of `G` and `N`.
-/

namespace SkewBraces

variable {G G' N N' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
  [Group N] [Finite N] [Group N'] [Finite N']

/-- An isomorphism of additive groups identifies regular subgroups and preserves conjugacy. -/
private theorem exists_regSubCongrN (f : N ≃* N') :
    ∃ e : RegSub G N ≃ RegSub G N',
      ∀ H K, AutConj N H.val K.val ↔ AutConj N' (e H).val (e K).val := by
  let ψ : (⊤ : Subgroup (MulAut N')) ≃* MulAut N :=
    Subgroup.topEquiv.trans (MulAut.congr f).symm
  obtain ⟨e, he⟩ := exists_regSubTransport (θ := f) (D := fun _ => 1) (A := ⊤) (ψ := ψ)
    (fun u v => by simp)
    (fun β u => by
      have hβ : MulAut.congr f ((MulAut.congr f).symm β.val) = β.val :=
        (MulAut.congr f).apply_symm_apply _
      calc
        f (((MulAut.congr f).symm β.val) u) =
            (MulAut.congr f ((MulAut.congr f).symm β.val)) (f u) := by
          simp [MulAut.congr]
        _ = β.val (f u) := by rw [hβ])
    (fun _ => Subgroup.mem_top _) G
  have hle : ∀ H : RegSub G N', H.val ≤ holSubgroup (⊤ : Subgroup (MulAut N')) :=
    fun _ _ _ => mem_holSubgroup.2 (Subgroup.mem_top _)
  refine ⟨e.trans (Equiv.subtypeUnivEquiv hle), fun H K => (he H K).trans ?_⟩
  constructor
  · rintro ⟨α, -, hα⟩
    exact ⟨α, hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, Subgroup.mem_top _, hα⟩

/-- One equivalence of regular subgroups, used for both `e'` and `ẽ`. -/
private theorem exists_regSubCongr (e : G ≃* G') (f : N ≃* N') :
    ∃ φ : RegSub G N ≃ RegSub G' N',
      ∀ H K, AutConj N H.val K.val ↔ AutConj N' (φ H).val (φ K).val := by
  obtain ⟨eN, heN⟩ := exists_regSubCongrN (G := G) f
  let eG : RegSub G N' ≃ RegSub G' N' :=
    { toFun := fun H => ⟨H.val, H.property.1, H.property.2.map fun i => i.trans e⟩
      invFun := fun H => ⟨H.val, H.property.1, H.property.2.map fun i => i.trans e.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨eN.trans eG, fun H K => heN H K⟩

/-- `ẽ(G, N)` depends only on the isomorphism types of `G` and `N`. -/
theorem eTilde_congr (e : G ≃* G') (f : N ≃* N') : eTilde G N = eTilde G' N' :=
  Nat.card_congr (Quot.congr (exists_regSubCongr e f).choose
    fun H K => (exists_regSubCongr e f).choose_spec H K)

/-- `e'(G, N)` depends only on the isomorphism types of `G` and `N`. -/
theorem ePrime_congr (e : G ≃* G') (f : N ≃* N') : ePrime G N = ePrime G' N' :=
  Nat.card_congr (exists_regSubCongr e f).choose

/-- `e(G, N)` depends only on the isomorphism types of `G` and `N`. -/
theorem hgsCount_congr (e : G ≃* G') (f : N ≃* N') : hgsCount G N = hgsCount G' N' := by
  rw [hgsCount, hgsCount, ePrime_congr e f, Nat.card_congr (MulAut.congr e).toEquiv,
    Nat.card_congr (MulAut.congr f).toEquiv]

end SkewBraces
