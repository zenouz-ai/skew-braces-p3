import SkewBraces.HolM1
import SkewBraces.OrbitsCpCubed
import SkewBraces.TypesM1

set_option linter.style.header false

/-!
# Orbits of the Heisenberg families under `A`

We count the orbits of the two families of Theorem S under the linear subgroup `A`
corresponding to `Aut M₁`. Family I is counted from the `C_p³` orbits by the twist
duality of Lemma D, and family II is classified directly into four orbits. Together they give
the numbers of skew braces of type `M₁`.
-/

namespace SkewBraces.OrderP3

open Matrix.GeneralLinearGroup (det)

variable (p : ℕ) [Fact p.Prime]

/-- Conjugacy of family I subgroups under `A`. -/
def FamOneConjA (hp : 2 < p) (q q' : Cp2xCpParam p) : Prop :=
  ∃ α ∈ autM1Lin p, famOne p hp q' = (famOne p hp q).map (autConjHom α)

private lemma famOneConjA_iff (hp : 2 < p) (q q' : Cp2xCpParam p) :
    FamOneConjA p hp q q' ↔
      ∃ (g : GL (Fin 3) (ZMod p)) (X : GL (Fin 2) (ZMod p)) (f₁ f₂ : ZMod p),
        g.val = stabMat p (det X) X f₁ f₂ ∧
          famOne p hp q' = (famOne p hp q).map (autConjHom (autCpCubed p g)) := by
  constructor
  · rintro ⟨_, ⟨g, X, f₁, f₂, hg, rfl⟩, hmap⟩
    exact ⟨g, X, f₁, f₂, hg, hmap⟩
  · rintro ⟨g, X, f₁, f₂, hg, hmap⟩
    exact ⟨autCpCubed p g, ⟨g, X, f₁, f₂, hg, rfl⟩, hmap⟩

private lemma equivalence_famOneConjA (hp : 2 < p) : Equivalence (FamOneConjA p hp) :=
  ⟨fun _ => ⟨1, (autM1Lin p).one_mem, by rw [autConjHom_one, Subgroup.map_id]⟩,
   fun ⟨α, hα, hmap⟩ => ⟨α⁻¹, (autM1Lin p).inv_mem hα, by
     rw [hmap, Subgroup.map_map, ← autConjHom_mul, inv_mul_cancel, autConjHom_one,
       Subgroup.map_id]⟩,
   fun ⟨α, hα, h1⟩ ⟨β, hβ, h2⟩ => ⟨β * α, (autM1Lin p).mul_mem hβ hα, by
     rw [h2, h1, Subgroup.map_map, ← autConjHom_mul]⟩⟩

private lemma delta_of_stabMat_map (hp : 2 < p) {g : GL (Fin 3) (ZMod p)} {e : (ZMod p)ˣ}
    {X : GL (Fin 2) (ZMod p)} {f₁ f₂ : ZMod p} (hg : g.val = stabMat p e X f₁ f₂)
    {q q' : Cp2xCpParam p}
    (hmap : famOne p hp q' = (famOne p hp q).map (autConjHom (autCpCubed p g))) :
    X.val.det * paramDelta p q' = (e : ZMod p) * paramDelta p q := by
  by_cases hb : q.val.2.1 = 0
  · have hb' := (b_eq_zero_iff_conj p hp ⟨g, e, X, f₁, f₂, hg, hmap⟩).mp hb
    exact form_delta_of_mat p ((famOne_map_iff_formMat p hp hg q q' hb hb').mp hmap)
  · rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
    change b ≠ 0 at hb
    have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
    subst ht
    obtain ⟨l, n, hdet, hgL⟩ := lower_eq_of_X01 p hg ((stabMat_b_of_map p hp hg hmap).2 hb)
    have hq' := famOne_injective p hp
      (hmap.trans (famOne_map_lower p hp e l n (X.val 1 0) f₁ f₂ hgL a b c s))
    rw [hq', ← Matrix.GeneralLinearGroup.val_det_apply, hdet]
    simp only [paramDelta, Units.val_mul]
    field_simp [Units.ne_zero l, Units.ne_zero n]

private lemma famOneConjA_delta (hp : 2 < p) {q q' : Cp2xCpParam p}
    (h : FamOneConjA p hp q q') : paramDelta p q = paramDelta p q' := by
  obtain ⟨g, X, f₁, f₂, hg, hmap⟩ := (famOneConjA_iff p hp q q').mp h
  have hδ := delta_of_stabMat_map p hp hg hmap
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hδ
  exact (mul_left_cancel₀ (Matrix.isUnits_det_units X).ne_zero hδ).symm

private lemma famOneConjA_iff_famOneConj (hp : 2 < p) (q q' : Cp2xCpParam p)
    (hδ : paramDelta p q ≠ 0) (heq : paramDelta p q = paramDelta p q') :
    FamOneConjA p hp q q' ↔ FamOneConj p hp q q' := by
  constructor
  · intro h
    obtain ⟨g, X, f₁, f₂, hg, hmap⟩ := (famOneConjA_iff p hp q q').mp h
    exact ⟨g, det X, X, f₁, f₂, hg, hmap⟩
  · rintro ⟨g, e, X, f₁, f₂, hg, hmap⟩
    have hmul := delta_of_stabMat_map p hp hg hmap
    rw [← heq] at hmul
    have he : e = det X := Units.ext (by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      exact (mul_right_cancel₀ hδ hmul).symm)
    subst he
    exact (famOneConjA_iff p hp q q').mpr ⟨g, X, f₁, f₂, hg, hmap⟩

private lemma formMat_twistParam (d : ZMod p) {q : Cp2xCpParam p} (hb : q.val.2.1 = 0) :
    formMat p (twistParam p d q) =
      formMat p q + (d / 2) • !![(0 : ZMod p), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formMat, twistParam_val, hb, sub_eq_add_neg]

private lemma famOneConjA_twistParam_imp (hp : 2 < p) (d : ZMod p) {q q' : Cp2xCpParam p}
    (h : FamOneConjA p hp q q') :
    FamOneConjA p hp (twistParam p d q) (twistParam p d q') := by
  obtain ⟨g, X, f₁, f₂, hg, hmap⟩ := (famOneConjA_iff p hp q q').mp h
  refine (famOneConjA_iff p hp _ _).mpr ⟨g, X, f₁, f₂, hg, ?_⟩
  by_cases hb : q.val.2.1 = 0
  · have hb' := (b_eq_zero_iff_conj p hp ⟨g, det X, X, f₁, f₂, hg, hmap⟩).mp hb
    have hD := (famOne_map_iff_formMat p hp hg q q' hb hb').mp hmap
    refine (famOne_map_iff_formMat p hp hg (twistParam p d q) (twistParam p d q') hb hb').mpr ?_
    have hJ : X.val.transpose * !![(0 : ZMod p), 1; -1, 0] * X.val =
        (det X : ZMod p) • !![(0 : ZMod p), 1; -1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.val_det_apply,
          Matrix.det_fin_two] <;> ring
    rw [formMat_twistParam p d hb', formMat_twistParam p d hb, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hD, hJ, smul_add, smul_comm]
  · rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
    change b ≠ 0 at hb
    have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
    subst ht
    obtain ⟨l, n, hdet, hgL⟩ := lower_eq_of_X01 p hg ((stabMat_b_of_map p hp hg hmap).2 hb)
    have hq' := famOne_injective p hp
      (hmap.trans (famOne_map_lower p hp (det X) l n (X.val 1 0) f₁ f₂ hgL a b c s))
    rw [hq']
    have hstep := famOne_map_lower p hp (det X) l n (X.val 1 0) f₁ f₂ hgL
      (a + b * d / 2) b (c + d / 2) (s - d / 2)
    refine (congrArg (famOne p hp) ?_).trans hstep.symm
    apply Subtype.ext
    have hl : (l : ZMod p) ≠ 0 := Units.ne_zero l
    have hn : (n : ZMod p) ≠ 0 := Units.ne_zero n
    have h2 := two_ne_zero_zmod p hp
    refine (twistParam_val p d _).trans ?_
    simp only [hdet, Units.val_mul]
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · field_simp [hl, hn, h2]; ring
    · field_simp [hl, hn, h2]
    · field_simp [hl, hn, h2]

/-- Step 8, (D3): the twist commutes with conjugacy under `A`. -/
theorem famOneConjA_twistParam (hp : 2 < p) (d : ZMod p) (q q' : Cp2xCpParam p) :
    FamOneConjA p hp q q' ↔ FamOneConjA p hp (twistParam p d q) (twistParam p d q') :=
  ⟨famOneConjA_twistParam_imp p hp d, fun h => by
    simpa only [show ∀ u, twistParam p (-d) (twistParam p d u) = u from (twistParam p d).left_inv]
      using famOneConjA_twistParam_imp p hp (-d) h⟩

private lemma famOneConj_scale (hp : 2 < p) (q : Cp2xCpParam p)
    (hδ : paramDelta p q ≠ 0) (d : ZMod p) (hd : d ≠ 0) :
    ∃ y, FamOneConj p hp q y ∧ paramDelta p y = d := by
  let e : (ZMod p)ˣ := Units.mk0 (d / paramDelta p q) (div_ne_zero hd hδ)
  obtain ⟨g, hg⟩ := exists_stabMat p e 1 0 0
  have hδmul : (e : ZMod p) * paramDelta p q = d := div_mul_cancel₀ d hδ
  by_cases hb : q.val.2.1 = 0
  · let y : Cp2xCpParam p :=
      ⟨((e : ZMod p) * q.val.1, 0, (e : ZMod p) * q.val.2.2.1,
        (e : ZMod p) * q.val.2.2.2.1, (e : ZMod p) * q.val.2.2.2.2), zero_mul _⟩
    refine ⟨y, ⟨g, e, 1, 0, 0, hg, (famOne_map_iff_formMat p hp hg q y hb rfl).mpr ?_⟩,
      by simpa only [paramDelta, y, ← mul_sub] using hδmul⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [formMat, y]
  · rcases q with ⟨⟨a, b, c, s, t⟩, hbt⟩
    change b ≠ 0 at hb
    have ht : t = 0 := (mul_eq_zero.mp hbt).resolve_left hb
    subst ht
    have hgL : g.val = !![(e : ZMod p), 0, 0; 0, (1 : ZMod p), 0; 0, 0, (1 : ZMod p)] := by
      rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [stabMat]
    refine ⟨_, ⟨g, e, 1, 0, 0, hg, (famOne_map_lower p hp e 1 1 0 0 0 hgL a b c s).symm⟩,
      by simpa only [paramDelta, Units.val_one, mul_one, div_one, ← mul_sub] using hδmul⟩

private lemma card_famOneOrbitsA_delta (hp : 2 < p) (d : ZMod p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // paramDelta p q = d} =>
      FamOneConjA p hp q.val q'.val) = 2 * p + 1 := by
  have : Finite (Cp2xCpParam p) := Subtype.finite
  have hne : Nat.card (Quot fun q q' : {q : Cp2xCpParam p // paramDelta p q ≠ 0} =>
      FamOneConj p hp q.val q'.val) = 2 * p + 1 := by
    rw [← card_famOneOrbits_of_ne p hp]
    symm
    exact Nat.card_congr (Quot.congr
      (Equiv.subtypeEquiv (Equiv.refl _) fun q => by simp [paramDelta, sub_ne_zero])
      fun _ _ => Iff.rfl)
  rw [← hne]
  exact card_quot_fiber (FamOneConj p hp) (FamOneConjA p hp)
    (equivalence_famOneConj p hp) (equivalence_famOneConjA p hp) (paramDelta p)
    (fun _ _ h => famOneConjA_delta p hp h) (famOneConjA_iff_famOneConj p hp)
    (famOneConj_scale p hp) (twistParam p) (twistParam_delta p hp)
    (famOneConjA_twistParam p hp) d

/-- Step 8: family I with `c = s` has `2p + 1` orbits under `A`. -/
theorem card_famOneOrbitsA_of_eq (hp : 2 < p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} =>
      FamOneConjA p hp q.val q'.val) = 2 * p + 1 := by
  rw [← card_famOneOrbitsA_delta p hp 0]
  exact Nat.card_congr (Quot.congr
    (Equiv.subtypeEquiv (Equiv.refl _) fun q => by simp [paramDelta, sub_eq_zero])
    fun _ _ => Iff.rfl)

/-- Step 8: family I with `c ≠ s` has `(p - 1)(2p + 1)` orbits under `A`. -/
theorem card_famOneOrbitsA_of_ne (hp : 2 < p) :
    Nat.card (Quot fun q q' : {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1} =>
      FamOneConjA p hp q.val q'.val) = (p - 1) * (2 * p + 1) := by
  have : Finite (Cp2xCpParam p) := Subtype.finite
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h := card_quot_ne_zero (FamOneConjA p hp) (paramDelta p)
    (fun _ _ h => famOneConjA_delta p hp h) (2 * p + 1)
    fun d _ => card_famOneOrbitsA_delta p hp d
  rw [Nat.card_zmod] at h
  rw [← h]
  exact Nat.card_congr (Quot.congr
    (Equiv.subtypeEquiv (Equiv.refl _) fun q => by simp [paramDelta, sub_ne_zero])
    fun _ _ => Iff.rfl)

/-- Conjugacy of family II subgroups under `A`, for the parameters `(κ, r, q, w)`. -/
def FamTwoConjA (hp : 2 < p) (v v' : (ZMod p)ˣ × ZMod p × ZMod p × ZMod p) : Prop :=
  ∃ α ∈ autM1Lin p, famTwo p hp v'.1 v'.2.1 v'.2.2.1 v'.2.2.2 =
    (famTwo p hp v.1 v.2.1 v.2.2.1 v.2.2.2).map (autConjHom α)

private lemma famTwoConjA_iff (hp : 2 < p)
    (v v' : (ZMod p)ˣ × ZMod p × ZMod p × ZMod p) :
    FamTwoConjA p hp v v' ↔
      (IsSquare (v.1 : ZMod p) ↔ IsSquare (v'.1 : ZMod p)) ∧ (v.2.2.2 = 0 ↔ v'.2.2.2 = 0) := by
  rcases v with ⟨k, r, q, w⟩
  rcases v' with ⟨k', r', q', w'⟩
  constructor
  · rintro ⟨_, ⟨g, X, f₁, f₂, hg, rfl⟩, hmap⟩
    have h01 := X01_of_famTwo_map p hp hg hmap
    obtain ⟨l, n, hdet, hgL⟩ := lower_eq_of_X01 p hg h01
    rw [hdet, Units.val_mul] at hgL
    have hv := @famTwo_injective p _ hp (k', r', q', w')
      (l ^ 2 * k, _, _, (n : ZMod p) * w / l)
      (hmap.trans (famTwo_map_lower p hp l n (X.val 1 0) f₁ f₂ hgL k r q w))
    simp only [Prod.mk.injEq] at hv
    obtain ⟨hk', _, _, hw'⟩ := hv
    refine ⟨?_, ?_⟩
    · rw [hk', Units.val_mul, Units.val_pow_eq_pow_val]
      refine ⟨fun ⟨u, hu⟩ => ⟨l * u, by rw [hu]; ring⟩,
        fun ⟨u, hu⟩ => ⟨u / l, ?_⟩⟩
      field_simp [Units.ne_zero l]
      linear_combination hu
    · rw [hw']
      simp only [div_eq_zero_iff, mul_eq_zero, Units.ne_zero, false_or, or_false]
  · rintro ⟨hsq, hwiff⟩
    obtain ⟨u, hu, hk'⟩ := square_ratio p (Units.ne_zero k) (Units.ne_zero k') hsq
    let l : (ZMod p)ˣ := Units.mk0 u hu
    obtain ⟨n, hn⟩ : ∃ n : (ZMod p)ˣ, (n : ZMod p) * w / l = w' := by
      by_cases hw : w = 0
      · exact ⟨1, by rw [hw, mul_zero, zero_div]; exact (hwiff.mp hw).symm⟩
      · have hw' : w' ≠ 0 := mt hwiff.mpr hw
        refine ⟨Units.mk0 (w' * l / w) (div_ne_zero (mul_ne_zero hw' (Units.ne_zero l)) hw), ?_⟩
        change (w' * l / w) * w / l = w'
        field_simp [hw, Units.ne_zero l]
    let f₂ : ZMod p := (r' - l * r) * n
    let f₁ : ZMod p := (q' - n * q + n * w / (2 * l) * (l - 1)) * l
    let X : GL (Fin 2) (ZMod p) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(l : ZMod p), 0; 0, (n : ZMod p)]
        (by rw [Matrix.det_fin_two]; simp [mul_ne_zero (Units.ne_zero l) (Units.ne_zero n)])
    have hdet : det X = l * n := Units.ext (by
      simp [Matrix.GeneralLinearGroup.val_det_apply, X, Matrix.det_fin_two])
    obtain ⟨g, hg⟩ := exists_stabMat p (det X) X f₁ f₂
    have hgL : g.val = !![(l * n : ZMod p), f₂, f₁; 0, (n : ZMod p), 0; 0, 0, (l : ZMod p)] := by
      rw [hg, hdet]; ext i j; fin_cases i <;> fin_cases j <;> simp [stabMat, X]
    refine ⟨autCpCubed p g, ⟨g, X, f₁, f₂, hg, rfl⟩, ?_⟩
    rw [famTwo_map_lower p hp l n 0 f₁ f₂ hgL k r q w,
      show l ^ 2 * k = k' from Units.ext (by simp [l, hk', mul_comm]),
      show l * r + f₂ / n = r' by simp only [f₂]; field_simp [Units.ne_zero n]; ring,
      show n * q + f₁ / l - 0 * r' / l - n * w / (2 * l) * (l - 1) = q' by
        simp only [f₁]; field_simp [Units.ne_zero l, two_ne_zero_zmod p hp]; ring,
      hn]

/-- Step 9: family II has four orbits under `A`. -/
theorem card_famTwoOrbitsA (hp : 2 < p) : Nat.card (Quot (FamTwoConjA p hp)) = 4 := by
  classical
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hd0 : d ≠ 0 := fun h => hd (h ▸ ⟨0, by ring⟩)
  let dU : (ZMod p)ˣ := Units.mk0 d hd0
  let inv (v : (ZMod p)ˣ × ZMod p × ZMod p × ZMod p) : Bool × Bool :=
    (decide (IsSquare (v.1 : ZMod p)), decide (v.2.2.2 = 0))
  let rep (b : Bool × Bool) : (ZMod p)ˣ × ZMod p × ZMod p × ZMod p :=
    (if b.1 then 1 else dU, 0, 0, if b.2 then 0 else 1)
  have hinv : ∀ v v', FamTwoConjA p hp v v' → inv v = inv v' := fun v v' h => by
    obtain ⟨h1, h2⟩ := (famTwoConjA_iff p hp v v').mp h
    exact Prod.ext (decide_eq_decide.mpr h1) (decide_eq_decide.mpr h2)
  have hreach : ∀ v, FamTwoConjA p hp v (rep (inv v)) := fun v =>
    (famTwoConjA_iff p hp v (rep (inv v))).mpr ⟨by
      by_cases hs : IsSquare (v.1 : ZMod p)
      · simp [inv, rep, hs]
      · simp only [inv, rep, hs, decide_false, Bool.false_eq_true, ↓reduceIte, dU, Units.val_mk0,
          hd],
      by by_cases hw : v.2.2.2 = 0 <;> simp [inv, rep, hw]⟩
  have hnf : ∀ b, inv (rep b) = b := fun ⟨b₁, b₂⟩ => by
    cases b₁ <;> cases b₂ <;>
      simp only [inv, rep, ↓reduceIte, Bool.false_eq_true, Units.val_one, IsSquare.one,
        decide_true, dU, Units.val_mk0, hd, decide_false, one_ne_zero]
  rw [Nat.card_congr
    { toFun := Quot.lift inv hinv
      invFun := Quot.mk _ ∘ rep
      left_inv := Quot.ind fun v => (Quot.sound (hreach v)).symm
      right_inv := hnf }]
  simp

/-- Skew braces of type `M₁` are the `A`-classes of any complete list of representatives. -/
private theorem eTilde_M1_eq_card (hp : 2 < p) {G P : Type*} [Group G] [Finite G]
    (rep : P → Subgroup (Hol (CpCubed p))) (hreg : ∀ x, IsRegular (rep x))
    (hG : ∀ x, Nonempty (rep x ≃* G)) (hle : ∀ x, rep x ≤ holSubgroup (autM1Lin p))
    (hsurj : ∀ H : Subgroup (Hol (CpCubed p)), IsRegular H → Nonempty (H ≃* G) →
      H ≤ holSubgroup (autM1Lin p) → ∃ x, ∃ α ∈ autM1Lin p, rep x = H.map (autConjHom α)) :
    eTilde G (M1 p) = Nat.card (Quot fun x y : P =>
      ∃ α ∈ autM1Lin p, rep y = (rep x).map (autConjHom α)) := by
  obtain ⟨e, he⟩ := exists_regSub_M1_equiv p hp G
  let f (x : P) : RegSub G (M1 p) := e.symm ⟨⟨rep x, hreg x, hG x⟩, hle x⟩
  have hf (x : P) : (e (f x)).val.val = rep x := by simp [f]
  have hiff (x y : P) : AutConj (M1 p) (f x).val (f y).val ↔
      ∃ α ∈ autM1Lin p, rep y = (rep x).map (autConjHom α) := by rw [he, hf, hf]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quot.map f fun x y h => (hiff x y).mpr h) ⟨?_, ?_⟩)).symm
  · intro x y
    refine Quot.induction_on₂ x y fun x y h => Quot.sound ((hiff x y).mp ?_)
    exact (equivalence_autConj.comap fun H : RegSub G (M1 p) => H.val).eqvGen_iff.mp
      (Quot.eq.mp h)
  · refine Quot.ind fun H => ?_
    obtain ⟨x, α, hα, h⟩ := hsurj _ (e H).val.property.1 (e H).val.property.2 (e H).property
    have hx : AutConj (M1 p) H.val (f x).val := (he _ _).mpr ⟨α, hα, by rw [hf, h]⟩
    refine ⟨Quot.mk _ x, ?_⟩
    symm
    exact Quot.sound hx

/-- Step 10: the brace classes with `G = C_p³` are the orbits of family I with `c = s`. -/
theorem eTilde_CpCubed_M1_eq (hp : 3 < p) : eTilde (CpCubed p) (M1 p) = 2 * p + 1 := by
  have hp' : 2 < p := Nat.lt_of_succ_lt hp
  rw [← card_famOneOrbitsA_of_eq p hp']
  refine eTilde_M1_eq_card p hp' (fun q : {q : Cp2xCpParam p // q.val.2.2.1 = q.val.2.2.2.1} =>
    famOne p hp' q.val) (fun q => famOne_isRegular p hp' _)
    (fun q => famOne_iso_CpCubed p hp _ q.property)
    (fun q => famOne_le_autM1Lin p hp' _) ?_
  intro H hH hC hA
  have hiso (α) := (iso_invariant p (G := CpCubed p) α H).mpr hC
  obtain ⟨α, hα, ⟨q, hq⟩ | ⟨k, r, q, w, hq⟩⟩ := exists_autM1Lin_map_eq_fam p hp' hH hA
  · exact ⟨⟨q, (famOne_iso_iff p hp q).1.mp (hq ▸ hiso α)⟩, α, hα, hq.symm⟩
  · obtain ⟨e⟩ := hiso α
    obtain ⟨e'⟩ := famTwo_iso_M1 p hp k r q w
    rw [hq] at e
    exact ((isEmpty_mulEquiv_CpCubed_M1 p).false (e.symm.trans e')).elim

/-- Family I and family II do not mix under `A`, because `A` preserves `Z`. -/
private theorem famTwo_ne_map_famOne (hp : 2 < p) (v : Cp2xCpParam p) (k : (ZMod p)ˣ)
    (r q w : ZMod p) {α : MulAut (CpCubed p)} (hα : α ∈ autM1Lin p) :
    famTwo p hp k r q w ≠ (famOne p hp v).map (autConjHom α) := fun h =>
  famTwo_not_fixesZ p hp k r q w <| by
    rw [h, ← map_lineZ_of_mem_autM1Lin p hα]
    exact fixesLine_map p α (fixesLine_lineZ_famOne p hp v)

/-- Step 10: the brace classes with `G = M₁` are the orbits of family I with `c ≠ s` and of
family II. -/
theorem eTilde_M1_M1_eq (hp : 3 < p) : eTilde (M1 p) (M1 p) = 2 * p ^ 2 - p + 3 := by
  have hp' : 2 < p := Nat.lt_of_succ_lt hp
  let Q := {q : Cp2xCpParam p // q.val.2.2.1 ≠ q.val.2.2.2.1}
  let V := (ZMod p)ˣ × ZMod p × ZMod p × ZMod p
  let rep : Q ⊕ V → Subgroup (Hol (CpCubed p)) :=
    Sum.elim (fun q => famOne p hp' q.val) fun v => famTwo p hp' v.1 v.2.1 v.2.2.1 v.2.2.2
  rw [eTilde_M1_eq_card p hp' rep]
  · let R₁ := fun q q' : Q => FamOneConjA p hp' q.val q'.val
    let e : Quot (fun x y => ∃ α ∈ autM1Lin p, rep y = (rep x).map (autConjHom α)) ≃
        Quot R₁ ⊕ Quot (FamTwoConjA p hp') :=
      { toFun := Quot.lift (Sum.map (Quot.mk _) (Quot.mk _)) (by
          rintro (q | v) (q' | v') ⟨α, hα, h⟩
          · exact congrArg Sum.inl (Quot.sound ⟨α, hα, h⟩)
          · exact (famTwo_ne_map_famOne p hp' _ _ _ _ _ hα h).elim
          · refine (famTwo_ne_map_famOne p hp' q'.val v.1 v.2.1 v.2.2.1 v.2.2.2
              (inv_mem hα) ?_).elim
            change famOne p hp' q'.val = _ at h
            rw [h, map_aut_inv]
            rfl
          · exact congrArg Sum.inr (Quot.sound ⟨α, hα, h⟩))
        invFun := Sum.elim (Quot.map Sum.inl fun _ _ h => h) (Quot.map Sum.inr fun _ _ h => h)
        left_inv := Quot.ind (by rintro (q | v) <;> rfl)
        right_inv := by rintro (x | x) <;> exact Quot.inductionOn x fun _ => rfl }
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have : Finite (Cp2xCpParam p) := Subtype.finite
    have : Finite (Quot R₁) := Quot.finite _
    have : Finite (Quot (FamTwoConjA p hp')) := Quot.finite _
    rw [Nat.card_congr e, Nat.card_sum, card_famOneOrbitsA_of_ne p hp', card_famTwoOrbitsA p hp']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
    rw [Nat.add_sub_cancel_left]
    have : 2 * (1 + k) ^ 2 = (1 + k) + (k * (2 * (1 + k) + 1) + 1) := by ring
    omega
  · rintro (q | v)
    exacts [famOne_isRegular p hp' _, famTwo_isRegular p hp' _ _ _ _]
  · rintro (q | v)
    exacts [famOne_iso_M1 p hp _ q.property, famTwo_iso_M1 p hp _ _ _ _]
  · rintro (q | v)
    exacts [famOne_le_autM1Lin p hp' _, famTwo_le_autM1Lin p hp' _ _ _ _]
  · intro H hH hM hA
    obtain ⟨α, hα, ⟨q, hq⟩ | ⟨k, r, q, w, hq⟩⟩ := exists_autM1Lin_map_eq_fam p hp' hH hA
    · exact ⟨.inl ⟨q, (famOne_iso_iff p hp q).2.mp (hq ▸ (iso_invariant p α H).mpr hM)⟩,
        α, hα, hq.symm⟩
    · exact ⟨.inr (k, r, q, w), α, hα, hq.symm⟩

end SkewBraces.OrderP3
