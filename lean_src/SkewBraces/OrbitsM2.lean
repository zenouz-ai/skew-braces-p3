import SkewBraces.ConjCp2xCp
import SkewBraces.OrbitsCp2xCp
import SkewBraces.DualCount

set_option linter.style.header false

/-!
# Parameter orbits for `M₂`

Conjugacy under the matrices with lower right entry `1` is counted from the
`Aut(C_{p²} × C_p)` orbits of node 7, using the twist that adds a constant to `c - s`.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

/-- Conjugacy of parameters under `Aut M₂`: the matrices with lower right entry `1`. -/
def M2ParamConj (q q' : Cp2xCpParam p) : Prop :=
  ∃ (l : (ZMod p)ˣ) (r m : ZMod p), q' = cp2xCpConjParam p l r m 1 q

private def AutParamConj (q q' : Cp2xCpParam p) : Prop :=
  ∃ (l : (ZMod p)ˣ) (r m : ZMod p) (n : (ZMod p)ˣ), q' = cp2xCpConjParam p l r m n q

/-- The twist (5.2) commutes with conjugation by matrices with lower right entry `1`. -/
theorem twistParam_conjParam (hp : 2 < p) (d : ZMod p) (l : (ZMod p)ˣ) (r m : ZMod p)
    (q : Cp2xCpParam p) :
    twistParam p d (cp2xCpConjParam p l r m 1 q) =
      cp2xCpConjParam p l r m 1 (twistParam p d q) := by
  apply Subtype.ext
  have h2 := two_ne_zero_zmod p hp
  have hl := Units.ne_zero l
  refine (twistParam_val p d _).trans ?_
  simp only [cp2xCpConjParam, twistParam_val p d q, Units.val_one, one_pow, mul_one, div_one]
  rcases q with ⟨⟨a, b, c, s, t⟩, _⟩
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · field_simp [h2, hl]
    ring
  · ring
  · ring

private lemma m2ParamConj_delta {q q' : Cp2xCpParam p} (h : M2ParamConj p q q') :
    paramDelta p q = paramDelta p q' := by
  obtain ⟨l, r, m, rfl⟩ := h
  simp [paramDelta, cp2xCpConjParam_sub]

private lemma m2ParamConj_iff_aut (q q' : Cp2xCpParam p)
    (hδ : paramDelta p q ≠ 0) (heq : paramDelta p q = paramDelta p q') :
    M2ParamConj p q q' ↔ AutParamConj p q q' := by
  constructor
  · rintro ⟨l, r, m, hq⟩
    exact ⟨l, r, m, 1, hq⟩
  · rintro ⟨l, r, m, n, hq⟩
    have hn : n = 1 := by
      apply Units.ext
      have hsub := cp2xCpConjParam_sub p l r m n q
      simp only [paramDelta] at heq hδ hsub
      rw [hq] at heq
      have hdiv : (q.val.2.2.1 - q.val.2.2.2.1) / n = q.val.2.2.1 - q.val.2.2.2.1 :=
        hsub.symm.trans heq.symm
      have hmul : q.val.2.2.1 - q.val.2.2.2.1 =
          (q.val.2.2.1 - q.val.2.2.2.1) * n :=
        (div_eq_iff (Units.ne_zero n)).mp hdiv
      exact mul_left_cancel₀ hδ (hmul.symm.trans (mul_one _).symm)
    subst hn
    exact ⟨l, r, m, hq⟩

private lemma m2ParamConj_twist (hp : 2 < p) (d : ZMod p) (q q' : Cp2xCpParam p) :
    M2ParamConj p q q' ↔ M2ParamConj p (twistParam p d q) (twistParam p d q') := by
  constructor
  · rintro ⟨l, r, m, rfl⟩
    exact ⟨l, r, m, twistParam_conjParam p hp d l r m q⟩
  · rintro ⟨l, r, m, h⟩
    refine ⟨l, r, m, (twistParam p d).injective ?_⟩
    rw [h, twistParam_conjParam p hp]

private lemma equivalence_autParamConj (hp : 2 < p) : Equivalence (AutParamConj p) := by
  have hiff (q q' : Cp2xCpParam p) :
      AutParamConj p q q' ↔
        AutConj (Cp2xCp p) (cp2xCpSubgroup p hp q) (cp2xCpSubgroup p hp q') :=
    (autConj_cp2xCpSubgroup_iff p hp q q').symm
  refine ⟨fun q => (hiff q q).mpr (equivalence_autConj.refl _), ?_, ?_⟩
  · intro q q' h
    exact (hiff q' q).mpr (equivalence_autConj.symm ((hiff q q').mp h))
  · intro q q' q'' h h'
    exact (hiff q q'').mpr
      (equivalence_autConj.trans ((hiff q q').mp h) ((hiff q' q'').mp h'))

/-- Twisting `q` to `δ = 1` turns conjugacy with `n = 1` into full conjugacy with equal `δ`. -/
private lemma m2ParamConj_iff_twist (hp : 2 < p) (q q' : Cp2xCpParam p) :
    M2ParamConj p q q' ↔ paramDelta p q = paramDelta p q' ∧
      AutParamConj p (twistParam p (1 - paramDelta p q) q)
        (twistParam p (1 - paramDelta p q') q') := by
  have hone (x : Cp2xCpParam p) : paramDelta p (twistParam p (1 - paramDelta p x) x) = 1 := by
    rw [twistParam_delta p hp, add_sub_cancel]
  have key (heq : paramDelta p q = paramDelta p q') :
      M2ParamConj p q q' ↔ AutParamConj p (twistParam p (1 - paramDelta p q) q)
        (twistParam p (1 - paramDelta p q') q') := by
    rw [← m2ParamConj_iff_aut p _ _ (by rw [hone]; exact one_ne_zero) (by rw [hone, hone]), ← heq]
    exact m2ParamConj_twist p hp _ q q'
  exact ⟨fun h => ⟨m2ParamConj_delta p h, (key (m2ParamConj_delta p h)).mp h⟩,
    fun h => (key h.1).mpr h.2⟩

private lemma equivalence_m2ParamConj (hp : 2 < p) : Equivalence (M2ParamConj p) := by
  have hR := equivalence_autParamConj p hp
  simp only [funext₂ fun q q' => propext (m2ParamConj_iff_twist p hp q q')]
  exact ⟨fun _ => ⟨rfl, hR.refl _⟩, fun h => ⟨h.1.symm, hR.symm h.2⟩,
    fun h h' => ⟨h.1.trans h'.1, hR.trans h.2 h'.2⟩⟩

private lemma autParamConj_scale (q : Cp2xCpParam p) (hδ : paramDelta p q ≠ 0)
    (d : ZMod p) (hd : d ≠ 0) :
    ∃ y, AutParamConj p q y ∧ paramDelta p y = d := by
  let n : (ZMod p)ˣ := Units.mk0 (paramDelta p q / d) (div_ne_zero hδ hd)
  refine ⟨cp2xCpConjParam p 1 0 0 n q, ⟨1, 0, 0, n, rfl⟩, ?_⟩
  simp only [paramDelta, cp2xCpConjParam_sub]
  change paramDelta p q / (paramDelta p q / d) = d
  field_simp [hδ, hd]

private lemma card_autOrbits_delta_ne (hp : 2 < p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // paramDelta p q ≠ 0} =>
      AutParamConj p q.val q'.val) = 4 * p + 1 := by
  rw [← card_orbits_of_ne p hp]
  refine (Nat.card_congr (Quot.congr
    (Equiv.subtypeEquiv (Equiv.refl _) fun q => by simp [paramDelta, sub_ne_zero]) ?_)).symm
  intro q q'
  rfl

/-- Lemma D for the parameters: each value of `c - s` has `4p + 1` orbits. -/
private lemma card_m2Orbits_delta (hp : 2 < p) (d : ZMod p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // paramDelta p q = d} =>
      M2ParamConj p q.val q'.val) = 4 * p + 1 := by
  have : Finite (Cp2xCpParam p) := Subtype.finite
  rw [← card_autOrbits_delta_ne p hp]
  exact card_quot_fiber (AutParamConj p) (M2ParamConj p)
    (equivalence_autParamConj p hp) (equivalence_m2ParamConj p hp) (paramDelta p)
    (fun _ _ h => m2ParamConj_delta p h) (m2ParamConj_iff_aut p) (autParamConj_scale p)
    (twistParam p) (twistParam_delta p hp) (m2ParamConj_twist p hp) d

/-- On `c = s` there are `4p + 1` orbits under matrices with lower right entry `1`. -/
theorem card_m2Orbits_of_eq (hp : 2 < p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} =>
      M2ParamConj p q.val q'.val) = 4 * p + 1 := by
  rw [← card_m2Orbits_delta p hp 0]
  exact Nat.card_congr (Quot.congr
    (Equiv.subtypeEquiv (Equiv.refl _) fun q => by simp [paramDelta, sub_eq_zero])
    fun _ _ => Iff.rfl)

/-- On `c ≠ s` there are `(p - 1)(4p + 1)` orbits under matrices with lower right entry `1`. -/
theorem card_m2Orbits_of_ne (hp : 2 < p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} =>
      M2ParamConj p q.val q'.val) = (p - 1) * (4 * p + 1) := by
  have : Finite (Cp2xCpParam p) := Subtype.finite
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h := card_quot_ne_zero (M2ParamConj p) (paramDelta p)
    (fun _ _ h => m2ParamConj_delta p h) (4 * p + 1) fun d _ => card_m2Orbits_delta p hp d
  rw [Nat.card_zmod] at h
  rw [← h]
  exact Nat.card_congr (Quot.congr
    (Equiv.subtypeEquiv (Equiv.refl _) fun q => by simp [paramDelta, sub_ne_zero])
    fun _ _ => Iff.rfl)

end SkewBraces.OrderP3
