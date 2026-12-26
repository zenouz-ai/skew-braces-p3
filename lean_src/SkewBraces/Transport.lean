import SkewBraces.Sylow

set_option linter.style.header false

/-!
# Transport of regular subgroups

Lemma T transports the holomorph action, regular subgroups and automorphism conjugacy
along a bijection satisfying the identities in the node 8 plan.
-/

namespace SkewBraces

variable {N M : Type*} [Group N] [Group M] (θ : N ≃ M) (D : N → MulAut M)
  (A : Subgroup (MulAut M)) (ψ : A ≃* MulAut N)

private theorem holAct_faithful {g h : Hol N} (hact : ∀ v, holAct g v = holAct h v) :
    g = h := by
  have hleft : g.left = h.left := by
    simpa only [holAct, map_one, mul_one] using hact 1
  refine SemidirectProduct.ext hleft (MulEquiv.ext fun v => ?_)
  apply mul_left_cancel (a := g.left)
  simpa only [holAct, ← hleft] using hact v

private theorem transport_one (hmul : ∀ u v, θ (u * v) = θ u * D u (θ v)) :
    θ 1 = 1 := by
  apply (D 1).injective
  rw [map_one (D 1)]
  apply mul_left_cancel (a := θ 1)
  simpa only [one_mul, mul_one] using (hmul 1 1).symm

/-- Lemma T: the holomorph isomorphism intertwines the actions and transports automorphisms. -/
theorem exists_holTransport (hmul : ∀ u v, θ (u * v) = θ u * D u (θ v))
    (hψ : ∀ (β : A) (u : N), θ (ψ β u) = β.val (θ u)) (hD : ∀ u, D u ∈ A) :
    ∃ Φ : Hol N ≃* holSubgroup A,
      (∀ h v, holAct (Φ h).val (θ v) = θ (holAct h v)) ∧
      ∀ β : A, (Φ (SemidirectProduct.inr (ψ β))).val = SemidirectProduct.inr β.val := by
  let f (h : Hol N) : holSubgroup A :=
    ⟨⟨θ h.left, D h.left * (ψ.symm h.right).val⟩,
      A.mul_mem (hD h.left) (ψ.symm h.right).property⟩
  have hact (h : Hol N) (v : N) : holAct (f h).val (θ v) = θ (holAct h v) := by
    change θ h.left * (D h.left * (ψ.symm h.right).val) (θ v) = θ (h.left * h.right v)
    rw [MulAut.mul_apply, ← hψ, ψ.apply_symm_apply, hmul]
  let F : Hol N →* holSubgroup A :=
    { toFun := f
      map_one' := by
        apply Subtype.ext
        apply holAct_faithful
        intro w
        obtain ⟨v, rfl⟩ := θ.surjective w
        rw [hact, Subgroup.coe_one, holAct_one, holAct_one]
      map_mul' := fun g h => by
        apply Subtype.ext
        apply holAct_faithful
        intro w
        obtain ⟨v, rfl⟩ := θ.surjective w
        change holAct (f (g * h)).val (θ v) = holAct ((f g).val * (f h).val) (θ v)
        rw [hact, holAct_mul, holAct_mul, hact, hact] }
  have hinj : Function.Injective F := by
    intro g h heq
    apply holAct_faithful
    intro v
    apply θ.injective
    rw [← hact, ← hact]
    exact congrArg (fun k : holSubgroup A => holAct k.val (θ v)) heq
  have hsurj : Function.Surjective F := by
    intro k
    let u := θ.symm k.val.left
    let β : A := ⟨(D u)⁻¹ * k.val.right, A.mul_mem (A.inv_mem (hD u)) k.property⟩
    refine ⟨⟨u, ψ β⟩, Subtype.ext (SemidirectProduct.ext (θ.apply_symm_apply _) ?_)⟩
    change D u * (ψ.symm (ψ β)).val = k.val.right
    rw [ψ.symm_apply_apply]
    exact mul_inv_cancel_left (D u) k.val.right
  have hθ := transport_one θ D hmul
  have hD₁ : D 1 = 1 := by
    apply MulEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := θ.surjective w
    simpa only [hθ, one_mul, MulAut.one_apply] using (hmul 1 v).symm
  refine ⟨MulEquiv.ofBijective F ⟨hinj, hsurj⟩, hact, ?_⟩
  intro β
  apply SemidirectProduct.ext hθ
  change D 1 * (ψ.symm (ψ β)).val = β.val
  rw [ψ.symm_apply_apply, hD₁, one_mul]

/-- Lemma T: transport preserves regular subgroups of type `G` and their conjugacy relation. -/
theorem exists_regSubTransport [Finite N] [Finite M]
    (hmul : ∀ u v, θ (u * v) = θ u * D u (θ v))
    (hψ : ∀ (β : A) (u : N), θ (ψ β u) = β.val (θ u)) (hD : ∀ u, D u ∈ A)
    (G : Type*) [Group G] [Finite G] :
    ∃ e : RegSub G N ≃ {H : RegSub G M // H.val ≤ holSubgroup A},
      ∀ H K, AutConj N H.val K.val ↔
        ∃ α ∈ A, (e K).val.val = (e H).val.val.map (autConjHom α) := by
  obtain ⟨Φ, hact, hinr⟩ := exists_holTransport θ D A ψ hmul hψ hD
  let f := (holSubgroup A).subtype.comp Φ.toMonoidHom
  have hf : Function.Injective f := (holSubgroup A).subtype_injective.comp Φ.injective
  have transports (H : Subgroup (Hol N)) :
      (IsRegular H ∧ Nonempty (H ≃* G)) ↔
        (IsRegular (H.map f) ∧ Nonempty (H.map f ≃* G)) := by
    let i := H.equivMapOfInjective f hf
    have heval : (fun k : H.map f => holAct k.val 1) ∘ i.toEquiv =
        θ ∘ (fun h : H => holAct h.val 1) := by
      funext h
      change holAct (Φ h.val).val 1 = θ (holAct h.val 1)
      rw [← transport_one θ D hmul, hact]
    refine and_congr ?_ (Nonempty.congr (fun e => i.symm.trans e) (fun e => i.trans e))
    rw [isRegular_iff_bijective, isRegular_iff_bijective,
      ← i.toEquiv.bijective_comp, heval, θ.comp_bijective]
  let transport (H : RegSub G N) : {K : RegSub G M // K.val ≤ holSubgroup A} :=
    ⟨⟨H.val.map f, (transports H.val).mp H.property⟩, by
      change H.val.map ((holSubgroup A).subtype.comp Φ.toMonoidHom) ≤ holSubgroup A
      rw [← Subgroup.map_map]
      exact Subgroup.map_subtype_le _⟩
  have hbij : Function.Bijective transport := by
    refine ⟨?_, ?_⟩
    · intro H K heq
      apply Subtype.ext
      apply Subgroup.map_injective hf
      exact congrArg (fun L : {K : RegSub G M // K.val ≤ holSubgroup A} => L.val.val) heq
    · intro K
      let L := (K.val.val.subgroupOf (holSubgroup A)).comap Φ.toMonoidHom
      have hL : L.map f = K.val.val := by
        change L.map ((holSubgroup A).subtype.comp Φ.toMonoidHom) = _
        rw [← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective Φ.surjective,
          Subgroup.map_subgroupOf_eq_of_le K.property]
      have hK : IsRegular (L.map f) ∧ Nonempty (L.map f ≃* G) := by
        rw [hL]
        exact K.val.property
      exact ⟨⟨L, (transports L).mpr hK⟩, Subtype.ext (Subtype.ext hL)⟩
  have hconj (β : A) :
      f.comp (autConjHom (ψ β)) = (autConjHom β.val).comp f := by
    have hβ : f (SemidirectProduct.inr (ψ β)) = SemidirectProduct.inr β.val := hinr β
    apply MonoidHom.ext
    intro h
    simp only [MonoidHom.comp_apply, autConjHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul, map_inv, hβ]
  have hmap (H : Subgroup (Hol N)) (β : A) :
      (H.map (autConjHom (ψ β))).map f = (H.map f).map (autConjHom β.val) := by
    rw [Subgroup.map_map, Subgroup.map_map, hconj]
  refine ⟨Equiv.ofBijective transport hbij, ?_⟩
  intro H K
  change (∃ α : MulAut N, K.val = H.val.map (autConjHom α)) ↔
    ∃ α ∈ A, K.val.map f = (H.val.map f).map (autConjHom α)
  constructor
  · rintro ⟨α, hα⟩
    let β := ψ.symm α
    refine ⟨β.val, β.property, ?_⟩
    rw [← hmap H.val β, ψ.apply_symm_apply, ← hα]
  · rintro ⟨α, hα, heq⟩
    let β : A := ⟨α, hα⟩
    refine ⟨ψ β, Subgroup.map_injective hf ?_⟩
    rw [hmap]
    exact heq

end SkewBraces
