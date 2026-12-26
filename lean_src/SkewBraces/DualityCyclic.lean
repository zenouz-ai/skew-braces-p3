import SkewBraces.TheoremB
import SkewBraces.CyclicIndexP

set_option linter.style.header false

/-!
# A family for which the symmetry holds (Proposition `prop:cyclic`)

Let `A = C_{p^(n-1)} × C_p` and let `P = C_{p^(n-1)} ⋊ C_p` be non-abelian, `3 ≤ n < p`. In a skew brace with these two groups
let `Z` be the set of `p`-th powers and `T` the subgroup of order `p` of `Z`. Both are the same for the two operations.
`T` lies in the annihilator and contains all commutators, so the dual form of Theorem B exists here too.
-/

open SkewBraces.OrderP3
open scoped commutatorElement

noncomputable section
namespace SkewBraces
open SkewBrace

variable {p k : ℕ} [Fact p.Prime] {B : Type*} [Group B] {S : SkewBrace B} {x : B}

/-- The subgroup `T` of order `p` lies in the annihilator, if its elements are central for `⊙`. -/
private theorem base_le_annihilator (h : IsMaxCyclic p k x)
    (hc : ∀ z ∈ Subgroup.zpowers (x ^ p ^ (k - 1)), ∀ a, S.circ z a = S.circ a z) :
    Subgroup.zpowers (x ^ p ^ (k - 1)) ≤ S.annihilator := fun z hz => by
  have := h.finite
  exact mem_annihilator_of_central (h.powers_le_center (h.mem_base.mp hz).1)
    (lambdaFun_eq_self_of_card (IsPGroup.of_card h.card) _ h.card_base
      (fun a b hb => by rw [← S.lambdaAut_apply]; exact h.map_base _ hb) hz) (hc z hz)

private theorem isMaxCyclic_twist (h : IsMaxCyclic p k x) (ω : TwistForm S) : IsMaxCyclic p k (⟨x⟩ : Twist ω) :=
  h.of_orderOf ⟨Twist.val, Twist.mk, fun _ => rfl, fun _ => rfl⟩ fun u => orderOf_eq_orderOf_iff.mpr fun n => by
    change u.val ^ n = 1 ↔ _
    rw [← twist_pow_val]; exact ⟨fun h => Twist.ext h, congrArg Twist.val⟩

/-- Proposition 2.4: the second group is of the same kind, if the first one is abelian. -/
private theorem isMaxCyclic_circ {N : Type*} [Group N] {S : SkewBrace N} {x : N} (hN : ∀ a b : N, a * b = b * a)
    (h : IsMaxCyclic p k x) (hk : k + 1 < p) : IsMaxCyclic p k (⟨x⟩ : CircElem S) := by
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN }
  exact h.of_orderOf ⟨CircElem.val, CircElem.mk, fun _ => rfl, fun _ => rfl⟩ fun u =>
    (orderOf_circElem Fact.out hk h.card S u).symm

private theorem odd_card (h : IsMaxCyclic p k x) : Odd (Nat.card B) :=
  h.card ▸ ((Fact.out : p.Prime).odd_of_ne_two (by have := h.two_le; have := h.lt; omega)).pow

/-- The dual if `⊕` is not abelian: the form is `-½c`. -/
private theorem exists_isDual_of_circ_comm (h : IsMaxCyclic p k x) (hS : ∀ a b : CircElem S, a * b = b * a) :
    ∃ ω : TwistForm S, ω.IsDual := by
  have hTA := base_le_annihilator (S := S) h fun z _ a => circ_comm_iff.mp hS z a
  exact ⟨_, commForm_isDual (fun a b => hTA (h.mem_base.mpr ⟨h.commutator_mem a b, h.commutator_pow a b⟩))
    (odd_card h) hS⟩

section Comm
variable {N : Type*} [CommGroup N] {S : SkewBrace N} {x : N} (h : IsMaxCyclic p k x) (hk : k + 1 < p)
include h hk

/-- The `p`-th powers are the same for the two operations. -/
private theorem mem_powers_iff (z : N) :
    (⟨z⟩ : CircElem S) ∈ Subgroup.zpowers ((⟨x⟩ : CircElem S) ^ p) ↔ z ∈ Subgroup.zpowers (x ^ p) := by
  have hC : IsMaxCyclic p k (⟨x⟩ : CircElem S) := isMaxCyclic_circ mul_comm h hk
  have hle : ∀ u ∈ Subgroup.zpowers ((⟨x⟩ : CircElem S) ^ p), u.val ∈ Subgroup.zpowers (x ^ p) := fun u hu => by
    obtain ⟨b, rfl⟩ := hC.pow_iff.mp hu
    obtain ⟨f, -, hf⟩ := exists_circ_pow_eq Fact.out hk h.card S b 1
    rw [pow_one] at hf
    rw [hf, map_pow]; exact h.pow_mem _
  refine ⟨hle _, fun hz => ?_⟩
  have := h.finite
  let f : Subgroup.zpowers ((⟨x⟩ : CircElem S) ^ p) → Subgroup.zpowers (x ^ p) := fun u => ⟨u.val.val, hle _ u.2⟩
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun u v huv => Subtype.ext (CircElem.ext (congrArg Subtype.val huv)), hC.card_powers.trans h.card_powers.symm⟩
  obtain ⟨u, hu⟩ := hf.2 ⟨z, hz⟩
  exact (show (⟨z⟩ : CircElem S) = u.val from CircElem.ext (congrArg Subtype.val hu).symm) ▸ u.2

private theorem circ_comm_of_mem {z : N} (hz : z ∈ Subgroup.zpowers (x ^ p)) (a : N) : S.circ z a = S.circ a z :=
  (congrArg CircElem.val (Subgroup.mem_center_iff.mp
    ((isMaxCyclic_circ mul_comm h hk).powers_le_center ((mem_powers_iff (S := S) h hk z).mpr hz)) ⟨a⟩)).symm

/-- The dual form if `⊕` is abelian. Its values are in `T`, and it is trivial on `Z`. -/
private theorem exists_form : ∃ ω : TwistForm S, (∀ u v, ω.toFun u v ∈ Subgroup.zpowers (x ^ p ^ (k - 1))) ∧
    (∀ z ∈ Subgroup.zpowers (x ^ p), ∀ a, ω.toFun z a = 1) ∧
    ∀ u v : CircElem (twist ω), u * v = v * u := by
  have := h.finite
  have hC : IsMaxCyclic p k (⟨x⟩ : CircElem S) := isMaxCyclic_circ mul_comm h hk
  have hTZ : Subgroup.zpowers (x ^ p ^ (k - 1)) ≤ Subgroup.zpowers (x ^ p) := fun z hz => (h.mem_base.mp hz).1
  obtain ⟨ω, h1, h2, h3⟩ := exists_twist_circ_comm (S := S) (IsPGroup.of_card h.card) (odd_card h) mul_comm
    h.index_powers h.pow_mem (fun a z hz => by rw [← S.lambdaAut_apply]; exact h.map_powers _ hz)
    (fun z hz a => circ_comm_of_mem h hk hz a) h.card_base hTZ
    (base_le_annihilator h fun z hz a => circ_comm_of_mem h hk (hTZ hz) a) fun a b => by
      refine h.mem_base.mpr ⟨(mem_powers_iff (S := S) h hk (S.circComm a b)).mp (hC.commutator_mem (⟨a⟩ : CircElem S) ⟨b⟩), ?_⟩
      refine orderOf_dvd_iff_pow_eq_one.mp ?_
      change orderOf (⁅(⟨a⟩ : CircElem S), (⟨b⟩ : CircElem S)⁆).val ∣ p
      rw [← orderOf_circElem Fact.out hk h.card S]
      exact orderOf_dvd_of_pow_eq_one (hC.commutator_pow _ _)
  exact ⟨ω, h1, h2, circ_comm_iff.mpr h3⟩

/-- The twist does not change the `p^m`-th powers for `⊙`, if `m ≥ 2`. -/
private theorem circ_pow_twist {ω : TwistForm S} (hT : ∀ u v, ω.toFun u v ∈ Subgroup.zpowers (x ^ p ^ (k - 1)))
    (hZ : ∀ z ∈ Subgroup.zpowers (x ^ p), ∀ a, ω.toFun z a = 1) (a : N) {m : ℕ} (hm : 2 ≤ m) :
    ((⟨⟨a⟩⟩ : CircElem (twist ω)) ^ p ^ m).val.val = ((⟨a⟩ : CircElem S) ^ p ^ m).val := by
  have hC : IsMaxCyclic p k (⟨x⟩ : CircElem S) := isMaxCyclic_circ mul_comm h hk
  have hTA : Subgroup.zpowers (x ^ p ^ (k - 1)) ≤ S.annihilator :=
    base_le_annihilator h fun z hz a => circ_comm_of_mem h hk (h.mem_base.mp hz).1 a
  -- Powers agree up to `T`, and for elements of `Z` they agree.
  have h1 : ∀ n : ℕ, ∃ t ∈ Subgroup.zpowers (x ^ p ^ (k - 1)),
      ((⟨⟨a⟩⟩ : CircElem (twist ω)) ^ n).val.val = ((⟨a⟩ : CircElem S) ^ n).val * t := fun n => by
    induction n with
    | zero => exact ⟨1, one_mem _, by rw [pow_zero, pow_zero, mul_one]; exact S.circOne_eq_one.symm⟩
    | succ n ih =>
      obtain ⟨t, ht, hn⟩ := ih
      refine ⟨t * ω.toFun (((⟨a⟩ : CircElem S) ^ n).val * t) (S.lambdaFun (((⟨a⟩ : CircElem S) ^ n).val * t) a), mul_mem ht (hT _ _), ?_⟩
      rw [pow_succ, pow_succ, CircElem.val_mul, CircElem.val_mul, val_circ_twist, hn, circ_eq, circ_eq,
        lambdaAut_mul_ann (hTA ht), mul_right_comm _ t, mul_assoc _ t]
  have h2 : ∀ b ∈ Subgroup.zpowers (x ^ p), ∀ n : ℕ,
      ((⟨⟨b⟩⟩ : CircElem (twist ω)) ^ n).val.val = ((⟨b⟩ : CircElem S) ^ n).val := fun b hb n => by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact S.circOne_eq_one.symm
    | succ n ih => rw [pow_succ', pow_succ', CircElem.val_mul, CircElem.val_mul, val_circ_twist, hZ b hb, mul_one, ih]
  obtain ⟨t, ht, hp⟩ := h1 p
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  let z := (⟨a⟩ : CircElem S) ^ p
  have hz : z ∈ Subgroup.zpowers ((⟨x⟩ : CircElem S) ^ p) := hC.pow_mem _
  have hzt : (⟨z.val * t⟩ : CircElem S) = z * ⟨t⟩ := CircElem.ext <| by
    rw [CircElem.val_mul, circ_eq, (hTA ht).2.2]
  have ht1 : (⟨t⟩ : CircElem S) ^ p = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_circElem Fact.out hk h.card S]
    exact orderOf_dvd_of_pow_eq_one (h.mem_base.mp ht).2
  have hcomm : Commute z ⟨t⟩ := (Subgroup.mem_center_iff.mp (hC.powers_le_center hz) _).symm
  rw [pow_succ' p (m + 1), pow_mul, pow_mul,
    show (⟨⟨a⟩⟩ : CircElem (twist ω)) ^ p = ⟨⟨z.val * t⟩⟩ from CircElem.ext (Twist.ext hp),
    h2 (z.val * t) (mul_mem ((mem_powers_iff h hk _).mp hz) (h.mem_base.mp ht).1), hzt, hcomm.mul_pow, pow_succ' p m,
    pow_mul (⟨t⟩ : CircElem S), ht1, one_pow, mul_one]

/-- The second group of the dual is of the same kind too. -/
private theorem isMaxCyclic_circ_twist (hk3 : 3 ≤ k) {ω : TwistForm S}
    (hT : ∀ u v, ω.toFun u v ∈ Subgroup.zpowers (x ^ p ^ (k - 1)))
    (hZ : ∀ z ∈ Subgroup.zpowers (x ^ p), ∀ a, ω.toFun z a = 1) :
    IsMaxCyclic p k (⟨⟨x⟩⟩ : CircElem (twist ω)) := by
  have hp : p.Prime := Fact.out
  have := h.finite
  have hC : IsMaxCyclic p k (⟨x⟩ : CircElem S) := isMaxCyclic_circ mul_comm h hk
  have hcard : Nat.card (CircElem (twist ω)) = p ^ (k + 1) := (card_circElem _).trans ((card_twistElem ω).trans h.card)
  have key : ∀ (a : N) {m : ℕ}, 2 ≤ m → ((⟨⟨a⟩⟩ : CircElem (twist ω)) ^ p ^ m = 1 ↔ (⟨a⟩ : CircElem S) ^ p ^ m = 1) :=
    fun a m hm => by
      rw [CircElem.ext_iff, Twist.ext_iff, circ_pow_twist h hk hT hZ a hm, CircElem.ext_iff,
        show (1 : CircElem S).val = 1 from S.circOne_eq_one]; rfl
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨hcard, orderOf_eq_prime_pow (fun h1 => ?_) ((key x (by omega)).mpr (hC.pow_eq_one _)), fun hc => ?_, h.two_le, h.lt⟩
  · have h2 := orderOf_dvd_of_pow_eq_one ((key x (by omega)).mp h1)
    rw [hC.order] at h2
    exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2) (by omega)
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := CircElem (twist ω))
    have h2 := orderOf_dvd_of_pow_eq_one ((key g.val.val (m := m + 1) (by omega)).mpr (hC.pow_eq_one _))
    rw [show (⟨⟨g.val.val⟩⟩ : CircElem (twist ω)) = g from rfl, hg, hcard] at h2
    exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2) (by omega)

end Comm

/-! ### The two groups -/

section Groups
variable {A P : Type} [Group A] [Group P]

/-- `G` is the only group of its kind that is commutative, or the only one that is not. -/
private def IsUnique (p k : ℕ) (G : Type) [Group G] : Prop := ∀ (R : Type) [Group R] (r : R), IsMaxCyclic p k r →
  ((∀ a b : R, a * b = b * a) ↔ ∀ a b : G, a * b = b * a) → Nonempty (R ≃* G)

variable {a₀ : A} {b₀ : P} (hA : IsMaxCyclic p k a₀) (hP : IsMaxCyclic p k b₀) (hk : k + 1 < p)
  (uA : IsUnique p k A) (uP : IsUnique p k P) (hcA : ∀ a b : A, a * b = b * a) (hcP : ¬ ∀ a b : P, a * b = b * a)
include hA hP hk uA uP hcA hcP

omit hP in
private theorem hasDuals_right (hk3 : 3 ≤ k) : HasDuals P A := fun S => by
  have := hA.finite
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hcA }
  have hS : S.val.OneComm := oneComm_of_groups ⟨fun _ => hcP, fun _ => hcA⟩ S
  obtain ⟨ω, h1, h2, h3⟩ := exists_form (S := S.val) hA hk
  have hω : ω.IsDual := ⟨fun h => (h hcA).elim, fun _ => h3⟩
  have hc := (hω.comm_iff (IsPGroup.of_card hA.card) (odd_card hA) hS).1
  exact ⟨ω, hω, uP _ _ (isMaxCyclic_twist hA ω) ⟨fun h => (hc.mp h hcA).elim, fun h => (hcP h).elim⟩,
    uA _ _ (isMaxCyclic_circ_twist hA hk hk3 h1 h2) ⟨fun _ => hcA, fun _ => h3⟩⟩

omit hA in
private theorem hasDuals_left : HasDuals A P := fun S => by
  have := hP.finite
  have hS : S.val.OneComm := oneComm_of_groups ⟨fun h => (hcP h).elim, fun h => (h hcA).elim⟩ S
  have hS' : ∀ a b : CircElem S.val, a * b = b * a :=
    mul_comm_of_surjective S.2.some.symm.surjective S.2.some.symm.map_mul hcA
  obtain ⟨ω, hω⟩ := exists_isDual_of_circ_comm (S := S.val) hP hS'
  have hc := hω.comm_iff (IsPGroup.of_card hP.card) (odd_card hP) hS
  have hT := isMaxCyclic_twist hP ω
  exact ⟨ω, hω, uA _ _ hT ⟨fun _ => hcA, fun _ => hω.1 hcP⟩,
    uP _ _ (isMaxCyclic_circ (hω.1 hcP) hT hk) ⟨fun h => (hc.2.mp h hS').elim, fun h => (hcP h).elim⟩⟩

end Groups

/-- Proposition `prop:cyclic`: `ẽ(A, P) = ẽ(P, A)` and `|Aut P| e(A, P) = |Aut A| e(P, A)` for `A = C_{p^(n-1)} × C_p` and every
non-abelian `P = C_{p^(n-1)} ⋊ C_p`, if `3 ≤ n < p`. -/
theorem symmetry_of_cyclic_index_p {n : ℕ} (h3 : 3 ≤ n) (hn : n < p) (φ : Cyc p →* MulAut (Cyc (p ^ (n - 1))))
    (hφ : ¬ ∀ a b : Cyc (p ^ (n - 1)) ⋊[φ] Cyc p, a * b = b * a) :
    eTilde (Cyc (p ^ (n - 1)) × Cyc p) (Cyc (p ^ (n - 1)) ⋊[φ] Cyc p) =
        eTilde (Cyc (p ^ (n - 1)) ⋊[φ] Cyc p) (Cyc (p ^ (n - 1)) × Cyc p) ∧
      Nat.card (MulAut (Cyc (p ^ (n - 1)) ⋊[φ] Cyc p)) *
          hgsCount (Cyc (p ^ (n - 1)) × Cyc p) (Cyc (p ^ (n - 1)) ⋊[φ] Cyc p) =
        Nat.card (MulAut (Cyc (p ^ (n - 1)) × Cyc p)) *
          hgsCount (Cyc (p ^ (n - 1)) ⋊[φ] Cyc p) (Cyc (p ^ (n - 1)) × Cyc p) := by
  obtain ⟨k, hkn⟩ : ∃ k, k = n - 1 := ⟨_, rfl⟩
  revert φ
  rw [← hkn]
  intro φ hφ
  obtain rfl : n = k + 1 := by omega
  let i : Cyc (p ^ k) ⋊[(1 : Cyc p →* MulAut (Cyc (p ^ k)))] Cyc p ≃* Cyc (p ^ k) × Cyc p := SemidirectProduct.mulEquivProd
  have hE := isMaxCyclic_semi (p := p) (k := k) 1 (by omega) (by omega) (.inl rfl)
  have hA : IsMaxCyclic p k (i (semiGen 1)) := hE.of_orderOf i.symm.toEquiv fun r => i.symm.orderOf_eq r
  have hP := isMaxCyclic_semi φ (by omega) (by omega) (.inr hφ)
  have hcA : ∀ a b : Cyc (p ^ k) × Cyc p, a * b = b * a := mul_comm
  have hcE := mul_comm_of_surjective i.symm.surjective i.symm.map_mul hcA
  have uP : IsUnique p k (Cyc (p ^ k) ⋊[φ] Cyc p) := fun R _ r hr hc => hr.nonempty_mulEquiv φ hP hc.symm
  have uA : IsUnique p k (Cyc (p ^ k) × Cyc p) := fun R _ r hr hc =>
    (hr.nonempty_mulEquiv 1 hE ⟨fun _ => hc.mpr hcA, fun _ => hcE⟩).map (·.trans i)
  have := hA.finite
  have := hP.finite
  have h1 : HasDuals (Cyc (p ^ k) × Cyc p) (Cyc (p ^ k) ⋊[φ] Cyc p) := hasDuals_left hP hn uA uP hcA hφ
  have h2 : HasDuals (Cyc (p ^ k) ⋊[φ] Cyc p) (Cyc (p ^ k) × Cyc p) := by
    obtain rfl | hk3 : k = 2 ∨ 3 ≤ k := by omega
    · exact hasDuals_p3 (by omega) hA.card ⟨fun e => hφ (mul_comm_of_surjective (f := e.symm) e.symm.surjective e.symm.map_mul hcA)⟩
    · exact hasDuals_right hA hn uA uP hcA hφ hk3
  have o1 := fun S : GSkewBrace (Cyc (p ^ k) × Cyc p) (Cyc (p ^ k) ⋊[φ] Cyc p) =>
    oneComm_of_groups ⟨fun h => (hφ h).elim, fun h => (h hcA).elim⟩ S
  have o2 := fun S : GSkewBrace (Cyc (p ^ k) ⋊[φ] Cyc p) (Cyc (p ^ k) × Cyc p) =>
    oneComm_of_groups ⟨fun _ => hφ, fun _ => hcA⟩ S
  exact ⟨eTilde_eq_of_hasDuals (IsPGroup.of_card hA.card) (IsPGroup.of_card hP.card) (odd_card hA) (odd_card hP) o1 o2 h1 h2,
    hgsCount_eq_of_hasDuals (IsPGroup.of_card hA.card) (IsPGroup.of_card hP.card) (odd_card hA) (odd_card hP) o1 o2 h1 h2⟩

end SkewBraces
