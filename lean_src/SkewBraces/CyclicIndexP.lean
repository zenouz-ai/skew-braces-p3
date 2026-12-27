import SkewBraces.ElementOrders
import SkewBraces.GroupsP3
import SkewBraces.Recognition

set_option linter.style.header false

/-!
# Groups of order `p^(k+1)` with a cyclic subgroup of index `p`

Let `Q` be a non-cyclic group of order `p^(k+1)`, `p > 2`, `k ≥ 2`, with an element `x` of order `p^k`. Then the set of
`p`-th powers is the subgroup `⟨x^p⟩`. It has index `p²` and is central, and all commutators lie in its subgroup of
order `p`. Up to isomorphism there is one such group that is commutative and one that is not.
-/

open Finset SkewBraces.OrderP3
open scoped commutatorElement

noncomputable section
namespace SkewBraces

variable {p k : ℕ} [Fact p.Prime] {Q : Type*} [Group Q]

/-- For odd `p`, if `r^p ≡ 1 mod p^(k+1)`, then `r ≡ 1 mod p^k`. -/
theorem pow_dvd_sub_one_of_pow (hp2 : 2 < p) {r : ℤ} (h : (p : ℤ) ^ (k + 1) ∣ r ^ p - 1) : (p : ℤ) ^ k ∣ r - 1 := by
  have hp : p.Prime := Fact.out
  have h1 : (p : ℤ) ∣ r - 1 := by
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((dvd_pow_self (p : ℤ) k.succ_ne_zero).trans h)
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    push_cast at h2 ⊢
    rwa [ZMod.pow_card] at h2
  have h3 : ¬ (p : ℤ) ∣ r := fun hr => by
    have h4 : (p : ℤ) ∣ 1 := by simpa using dvd_sub hr h1
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h4)
  have h5 := Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two (by omega)) h1 h3 p
  rw [one_pow, (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hp.pos⟩).emultiplicity_self] at h5
  rw [pow_dvd_iff_le_emultiplicity, h5, Nat.cast_add, Nat.cast_one] at h
  exact pow_dvd_iff_le_emultiplicity.mpr ((ENat.add_le_add_iff_right (by simp)).mp h)

/-- Let `p` be odd, `⟨x⟩` normal of order `p^(k+1)` and `y^p ∈ ⟨x⟩`. Then `[y, x]^p = 1`. -/
theorem commutator_pow_eq_one (hp2 : 2 < p) {x y : Q} [hn : (Subgroup.zpowers x).Normal] (hx : orderOf x = p ^ (k + 1))
    (hy : y ^ p ∈ Subgroup.zpowers x) : ⁅y, x⁆ ^ p = 1 := by
  obtain ⟨r, hr⟩ := hn.conj_mem x (Subgroup.mem_zpowers x) y
  change x ^ r = y * x * y⁻¹ at hr
  have h1 : ∀ j : ℕ, y ^ j * x * (y ^ j)⁻¹ = x ^ r ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_inv_rev, show y * y ^ j * x * ((y ^ j)⁻¹ * y⁻¹) = y * (y ^ j * x * (y ^ j)⁻¹) * y⁻¹ by group, ih,
        ← conj_zpow, ← hr, ← zpow_mul, pow_succ']
  obtain ⟨i, hi⟩ := hy
  have h2 : x ^ (r ^ p - 1) = 1 := by
    rw [zpow_sub_one, ← h1 p, ← show x ^ i = y ^ p from hi]; group
  have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
  rw [hx, Nat.cast_pow] at h3
  obtain ⟨j, hj⟩ := pow_dvd_sub_one_of_pow hp2 h3
  rw [commutatorElement_def, ← hr, ← zpow_sub_one, hj, ← zpow_natCast, ← zpow_mul]
  refine orderOf_dvd_iff_zpow_eq_one.mp ⟨j, ?_⟩
  rw [hx]; push_cast; ring

private theorem zpow_eq_one_of_cast {w : Q} (hw : w ^ p = 1) {i : ℤ} (hi : (i : ZMod p) = 0) : w ^ i = 1 := by
  obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp hi
  rw [zpow_mul, zpow_natCast, hw, one_zpow]

/-- A non-cyclic group of order `p^(k+1)`, `p > 2`, `k ≥ 2`, with an element `x` of order `p^k`. -/
structure IsMaxCyclic (p k : ℕ) {Q : Type*} [Group Q] (x : Q) : Prop where
  card : Nat.card Q = p ^ (k + 1)
  order : orderOf x = p ^ k
  not_cyclic : ¬ IsCyclic Q
  two_le : 2 ≤ k
  two_lt : 2 < p

namespace IsMaxCyclic
variable {x : Q} (h : IsMaxCyclic p k x)
include h

theorem finite : Finite Q := Nat.finite_of_card_ne_zero (h.card ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem index : (Subgroup.zpowers x).index = p := by
  refine Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos k) ?_
  rw [← h.order, ← Nat.card_zpowers, Subgroup.index_mul_card, h.card, Nat.card_zpowers, h.order, pow_succ']

theorem normal : (Subgroup.zpowers x).Normal := by
  have := h.finite
  refine Subgroup.normal_of_index_eq_minFac_card ?_
  rw [h.index, h.card, (Fact.out : p.Prime).pow_minFac (by omega)]

/-- Every `p`-th power is in `⟨x^p⟩`: otherwise it generates `⟨x⟩`, and the group is cyclic. -/
theorem pow_mem (b : Q) : b ^ p ∈ Subgroup.zpowers (x ^ p) := by
  have hp : p.Prime := Fact.out
  have := h.finite
  have := h.normal
  obtain ⟨i, hi⟩ : b ^ p ∈ Subgroup.zpowers x := h.index ▸ Subgroup.pow_index_mem _ b
  by_cases hd : (p : ℤ) ∣ i
  · obtain ⟨j, rfl⟩ := hd
    exact ⟨j, by change (x ^ p) ^ j = b ^ p; rw [← hi]; change _ = x ^ ((p : ℤ) * j); rw [zpow_mul, zpow_natCast]⟩
  · refine (h.not_cyclic (isCyclic_of_orderOf_eq_card b ?_)).elim
    rw [h.card]
    refine orderOf_eq_prime_pow (fun h1 => hd ?_) (by rw [← h.card]; exact pow_card_eq_one')
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := h.two_le; omega⟩
    have h2 : x ^ (i * (p ^ m : ℕ)) = 1 := by
      rw [zpow_mul, zpow_natCast, show x ^ i = b ^ p from hi, ← pow_mul, ← pow_succ', ← hm, h1]
    have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
    rw [h.order, hm, pow_succ', Nat.cast_mul] at h3
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast (pow_pos hp.pos m).ne') h3

theorem pow_iff {z : Q} : z ∈ Subgroup.zpowers (x ^ p) ↔ ∃ b, b ^ p = z :=
  ⟨fun ⟨i, hi⟩ => ⟨x ^ i, (zpow_natCast _ _).symm.trans ((zpow_comm x i p).trans
    ((congrArg (· ^ i) (zpow_natCast x p)).trans hi))⟩, fun ⟨b, hb⟩ => hb ▸ h.pow_mem b⟩

theorem card_powers : Nat.card (Subgroup.zpowers (x ^ p)) = p ^ (k - 1) := by
  have hp : p.Prime := Fact.out
  have hk := h.two_le
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (h.order ▸ dvd_pow_self p (by omega)), h.order]
  exact Nat.div_eq_of_eq_mul_left hp.pos (by rw [← pow_succ]; congr 1; omega)

theorem index_powers : (Subgroup.zpowers (x ^ p)).index = p ^ 2 := by
  refine Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos (k - 1)) ?_
  nth_rw 1 [← h.card_powers]
  rw [Subgroup.index_mul_card, h.card, ← pow_add]; have := h.two_le; congr 1; omega

/-- The `p`-th powers are central. -/
theorem powers_le_center : Subgroup.zpowers (x ^ p) ≤ Subgroup.center Q := by
  have := h.finite
  have := h.normal
  rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
  intro y
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := h.two_le; omega⟩
  have hc := commutator_pow_eq_one h.two_lt (y := y) (hm ▸ h.order) (h.index ▸ Subgroup.pow_index_mem _ y)
  have hm : ⁅y, x⁆ ∈ Subgroup.zpowers x := by
    rw [commutatorElement_def]
    exact mul_mem (this.conj_mem _ (Subgroup.mem_zpowers x) y) (inv_mem (Subgroup.mem_zpowers x))
  obtain ⟨i, hi⟩ := hm
  have hcomm : Commute ⁅y, x⁆ x := hi ▸ (Commute.refl x).zpow_left i
  have h1 : y * x * y⁻¹ = ⁅y, x⁆ * x := by simp [commutatorElement_def]
  have h2 : y * x ^ p * y⁻¹ = x ^ p := by rw [← conj_pow, h1, hcomm.mul_pow, hc, one_mul]
  exact mul_inv_eq_iff_eq_mul.mp h2

/-- All commutators are `p`-th powers. -/
theorem commutator_mem (a b : Q) : ⁅a, b⁆ ∈ Subgroup.zpowers (x ^ p) := by
  have : (Subgroup.zpowers (x ^ p)).Normal := Subgroup.normal_of_le_center (h.powers_le_center)
  have hcard : Nat.card (Q ⧸ Subgroup.zpowers (x ^ p)) = p ^ 2 := h.index_powers
  have hcomm := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard).is_comm.comm
  rw [← QuotientGroup.eq_one_iff]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (hcomm (a : Q ⧸ _) b)

theorem commutator_central (a b : Q) : ⁅a, b⁆ ∈ Subgroup.center Q :=
  h.powers_le_center (h.commutator_mem a b)

/-- Commutators have order at most `p`. -/
theorem commutator_pow (a b : Q) : ⁅a, b⁆ ^ p = 1 := by
  have hc : Commute ⁅a, b⁆ b := Subgroup.mem_center_iff.mp (h.commutator_central a b) b |>.symm
  have h1 : a * b * a⁻¹ = ⁅a, b⁆ * b := by simp [commutatorElement_def]
  have h2 : a * b ^ p * a⁻¹ = ⁅a, b⁆ ^ p * b ^ p := by rw [← conj_pow, h1, hc.mul_pow]
  rw [Subgroup.mem_center_iff.mp (h.powers_le_center (h.pow_mem b)) a, mul_inv_cancel_right] at h2
  exact right_eq_mul.mp h2

theorem mul_pow (a b : Q) : (a * b) ^ p = a ^ p * b ^ p := by
  obtain ⟨t, ht⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) h.two_lt
  rw [mul_pow_of_commutator_central (h.commutator_central b a), ht, pow_mul, h.commutator_pow, one_pow, mul_one]

theorem pow_eq_one (b : Q) : b ^ p ^ k = 1 := by
  obtain ⟨i, hi⟩ := h.pow_mem b
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := h.two_le; omega⟩
  rw [hm, pow_succ', pow_mul, ← show (x ^ p) ^ i = b ^ p from hi, ← zpow_natCast, zpow_comm, zpow_natCast, ← pow_mul,
    ← pow_succ', ← hm, ← h.order, pow_orderOf_eq_one, one_zpow]

/-- The subgroup of order `p` in `⟨x^p⟩`. -/
theorem card_base : Nat.card (Subgroup.zpowers (x ^ p ^ (k - 1))) = p := by
  have hp : p.Prime := Fact.out
  rw [Nat.card_zpowers, orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (h.order ▸ pow_dvd_pow p (by omega)), h.order,
    Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by have := h.two_le; omega, pow_one]

theorem mem_base {z : Q} : z ∈ Subgroup.zpowers (x ^ p ^ (k - 1)) ↔ z ∈ Subgroup.zpowers (x ^ p) ∧ z ^ p = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by have := h.two_le; omega⟩
  have hk : k - 1 = m + 1 := by omega
  constructor
  · intro hz
    refine ⟨Subgroup.zpowers_le.mpr ?_ hz, ?_⟩
    · rw [hk, pow_succ', pow_mul]; exact Subgroup.npow_mem_zpowers _ _
    · rw [← h.card_base]; exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : Subgroup.zpowers _)))
  · rintro ⟨⟨i, rfl⟩, hz⟩
    have hz' : x ^ ((p : ℤ) * i * p) = 1 := by rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]; exact hz
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hz'
    rw [h.order, hm, show p ^ (m + 2) = p * p ^ m * p by ring, Nat.cast_mul, Nat.cast_mul] at h1
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨j, rfl⟩ := Int.dvd_of_mul_dvd_mul_left hp0 (Int.dvd_of_mul_dvd_mul_right hp0 h1)
    refine ⟨j, ?_⟩
    change (x ^ p ^ (k - 1)) ^ j = (x ^ p) ^ (((p ^ m : ℕ) : ℤ) * j)
    rw [hk, zpow_mul, zpow_natCast, ← pow_mul, pow_succ']

/-- Automorphisms preserve the set of `p`-th powers. -/
theorem map_powers (α : MulAut Q) {z : Q} (hz : z ∈ Subgroup.zpowers (x ^ p)) : α z ∈ Subgroup.zpowers (x ^ p) := by
  obtain ⟨b, rfl⟩ := h.pow_iff.mp hz
  rw [map_pow]; exact h.pow_mem _

theorem map_base (α : MulAut Q) {z : Q} (hz : z ∈ Subgroup.zpowers (x ^ p ^ (k - 1))) :
    α z ∈ Subgroup.zpowers (x ^ p ^ (k - 1)) := by
  have hz := h.mem_base.mp hz
  exact h.mem_base.mpr ⟨h.map_powers α hz.1, by rw [← map_pow, hz.2, map_one]⟩

/-- A bijection that preserves orders of elements preserves this kind of group. -/
theorem of_orderOf {R : Type*} [Group R] (e : R ≃ Q) (he : ∀ r, orderOf (e r) = orderOf r) :
    IsMaxCyclic p k (e.symm x) := by
  have := h.finite
  have := Finite.of_equiv Q e.symm
  refine ⟨(Nat.card_congr e).trans h.card, by rw [← he, e.apply_symm_apply, h.order], fun hc => ?_, h.two_le, h.two_lt⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := R)
  exact h.not_cyclic (isCyclic_of_orderOf_eq_card (e g) ((he g).trans (hg.trans (Nat.card_congr e))))

/-- There is an element of order `p` outside `⟨x⟩`. -/
theorem exists_compl : ∃ y, y ∉ Subgroup.zpowers x ∧ y ^ p = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Subgroup.zpowers x := by
    by_contra! hall
    exact h.not_cyclic ⟨x, hall⟩
  obtain ⟨i, hi⟩ := h.pow_mem y
  refine ⟨y * (x ^ i)⁻¹, fun hm => hy ?_, ?_⟩
  · simpa using mul_mem hm (Subgroup.zpow_mem_zpowers x i)
  · rw [h.mul_pow, inv_pow, ← hi, ← zpow_natCast (x ^ i), zpow_comm, zpow_natCast]; exact mul_inv_cancel _

/-- The group is generated by `x` and any `y` outside `⟨x⟩`. -/
theorem eq_top {y : Q} (hy : y ∉ Subgroup.zpowers x) {H : Subgroup Q} (hx : x ∈ H) (hyH : y ∈ H) : H = ⊤ := by
  have := h.finite
  have hlt : Subgroup.zpowers x < H :=
    lt_of_le_of_ne (Subgroup.zpowers_le.mpr hx) fun he => hy (he ▸ hyH)
  have h1 := Subgroup.index_strictAnti hlt
  have h2 := h.index ▸ Subgroup.index_dvd_of_le hlt.le
  rw [h.index] at h1
  exact Subgroup.index_eq_one.mp (((Nat.dvd_prime Fact.out).mp h2).resolve_right h1.ne)

theorem comm_of_commutator {y : Q} (hy : y ∉ Subgroup.zpowers x) (hc : ⁅y, x⁆ = 1) (a b : Q) : a * b = b * a := by
  have hyx := commutatorElement_eq_one_iff_mul_comm.mp hc
  have hcen : ∀ z : Q, z * x = x * z → z * y = y * z → z ∈ Subgroup.center Q := fun z h1 h2 => by
    have := h.eq_top hy (H := Subgroup.centralizer {z}) (Subgroup.mem_centralizer_singleton_iff.mpr h1.symm)
      (Subgroup.mem_centralizer_singleton_iff.mpr h2.symm)
    exact Subgroup.mem_center_iff.mpr fun g =>
      Subgroup.mem_centralizer_singleton_iff.mp (this ▸ Subgroup.mem_top g)
  have htop := h.eq_top hy (hcen x rfl hyx.symm) (hcen y hyx rfl)
  exact (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm

theorem commutator_pow_left (y : Q) (s : ℕ) : ⁅y ^ s, x⁆ = ⁅y, x⁆ ^ s := by
  have hc : Commute ⁅y, x⁆ x := (Subgroup.mem_center_iff.mp (h.commutator_central y x) x).symm
  have h1 : ∀ s : ℕ, y ^ s * x * (y ^ s)⁻¹ = ⁅y, x⁆ ^ s * x := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      have h2 := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (h.commutator_central y x) s) y
      rw [pow_succ', mul_inv_rev, show y * y ^ s * x * ((y ^ s)⁻¹ * y⁻¹) = y * (y ^ s * x * (y ^ s)⁻¹) * y⁻¹ by group, ih,
        ← mul_assoc, h2, mul_assoc, mul_assoc, show y * (x * y⁻¹) = ⁅y, x⁆ * x by simp [commutatorElement_def, mul_assoc],
        ← mul_assoc, pow_succ]
  rw [commutatorElement_def (y ^ s), h1, mul_inv_cancel_right]

/-- If `Q` and `R` are both commutative or both not, then `R` has an element `y'` of order `p` outside `⟨x'⟩` that acts on
`x'` as a given element `y` acts on `x`. -/
theorem exists_compl_of_commutator {R : Type*} [Group R] {x' : R} (h' : IsMaxCyclic p k x')
    (hQR : (∀ a b : Q, a * b = b * a) ↔ ∀ a b : R, a * b = b * a) {y : Q} (hy : y ∉ Subgroup.zpowers x) :
    ∃ (y' : R) (j : ℤ), y' ∉ Subgroup.zpowers x' ∧ y' ^ p = 1 ∧ ⁅y, x⁆ = (x ^ p ^ (k - 1)) ^ j ∧
      ⁅y', x'⁆ = (x' ^ p ^ (k - 1)) ^ j := by
  obtain ⟨y₁, hy₁, hp₁⟩ := h'.exists_compl
  by_cases hc : ⁅y, x⁆ = 1
  · exact ⟨y₁, 0, hy₁, hp₁, by rw [hc, zpow_zero],
      by rw [commutatorElement_eq_one_iff_mul_comm.mpr (hQR.mp (h.comm_of_commutator hy hc) _ _), zpow_zero]⟩
  obtain ⟨j, hj⟩ := h.mem_base.mpr ⟨h.commutator_mem y x, h.commutator_pow y x⟩
  obtain ⟨m, hm⟩ := h'.mem_base.mpr ⟨h'.commutator_mem y₁ x', h'.commutator_pow y₁ x'⟩
  have hw : (x' ^ p ^ (k - 1)) ^ p = 1 := (h'.mem_base.mp (Subgroup.mem_zpowers _)).2
  have hw' : (x ^ p ^ (k - 1)) ^ p = 1 := (h.mem_base.mp (Subgroup.mem_zpowers _)).2
  have hm0 : (m : ZMod p) ≠ 0 := fun h0 => hc <| commutatorElement_eq_one_iff_mul_comm.mpr <|
    hQR.mpr (h'.comm_of_commutator hy₁ (hm.symm.trans (zpow_eq_one_of_cast hw h0))) _ _
  let s : ℕ := ((j : ZMod p) * (m : ZMod p)⁻¹).val
  have hs : ⁅y₁ ^ s, x'⁆ = (x' ^ p ^ (k - 1)) ^ j := by
    rw [h'.commutator_pow_left, ← show (x' ^ p ^ (k - 1)) ^ m = ⁅y₁, x'⁆ from hm, ← zpow_natCast, ← zpow_mul,
      ← mul_inv_eq_one, ← zpow_neg, ← zpow_add]
    refine zpow_eq_one_of_cast hw ?_
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id, mul_comm (j : ZMod p), mul_inv_cancel_left₀ hm0, add_neg_cancel]
  refine ⟨y₁ ^ s, j, fun hmem => ?_, by rw [← pow_mul, mul_comm, pow_mul, hp₁, one_pow], hj.symm, hs⟩
  obtain ⟨i, hi⟩ := hmem
  refine hc (hj.symm.trans (zpow_eq_one_of_cast hw' ?_))
  have h1 : ⁅y₁ ^ s, x'⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (hi ▸ ((Commute.refl x').zpow_left i).eq)
  have h2 := orderOf_dvd_iff_zpow_eq_one.mpr (hs.symm.trans h1)
  rw [← Nat.card_zpowers, h'.card_base] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd j p).mpr h2

end IsMaxCyclic
/-! ### The two groups -/

private theorem cyc_eq_pow {n : ℕ} [NeZero n] (a : Cyc n) : ∃ m : ℕ, a = (Multiplicative.ofAdd 1) ^ m :=
  ⟨a.toAdd.val, by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl⟩

private theorem orderOf_gen (n : ℕ) : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

section Model
variable (φ : Cyc p →* MulAut (Cyc (p ^ k)))

/-- The generator of the normal factor of `C_{p^k} ⋊ C_p`. -/
abbrev semiGen : Cyc (p ^ k) ⋊[φ] Cyc p := SemidirectProduct.inl (Multiplicative.ofAdd 1)

theorem card_semi : Nat.card (Cyc (p ^ k) ⋊[φ] Cyc p) = p ^ (k + 1) := by
  rw [SemidirectProduct.card]
  change Nat.card (ZMod (p ^ k)) * Nat.card (ZMod p) = _
  rw [Nat.card_zmod, Nat.card_zmod, pow_succ]

instance : Finite (Cyc (p ^ k) ⋊[φ] Cyc p) :=
  Nat.finite_of_card_ne_zero (card_semi φ ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem orderOf_semiGen : orderOf (semiGen φ) = p ^ k :=
  (orderOf_injective _ SemidirectProduct.inl_injective _).trans (orderOf_gen _)

theorem isMaxCyclic_semi (hk2 : 2 ≤ k) (hp2 : 2 < p) (h : φ = 1 ∨ ¬ ∀ a b : Cyc (p ^ k) ⋊[φ] Cyc p, a * b = b * a) :
    IsMaxCyclic p k (semiGen φ) := by
  refine ⟨card_semi φ, orderOf_semiGen φ, fun hc => ?_, hk2, hp2⟩
  rcases h with rfl | h
  · have hp : p.Prime := Fact.out
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Cyc (p ^ k) ⋊[(1 : Cyc p →* MulAut (Cyc (p ^ k)))] Cyc p)
    have h1 : g ^ p ^ k = 1 := by
      refine SemidirectProduct.mulEquivProd.injective ?_
      rw [map_pow, map_one]
      refine Prod.ext ?_ ?_
      · obtain ⟨m, hm⟩ := cyc_eq_pow (SemidirectProduct.mulEquivProd g).1
        change (SemidirectProduct.mulEquivProd g).1 ^ p ^ k = 1
        rw [hm, ← pow_mul, mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp (orderOf_gen _).dvd, one_pow]
      · obtain ⟨m, hm⟩ := cyc_eq_pow (SemidirectProduct.mulEquivProd g).2
        change (SemidirectProduct.mulEquivProd g).2 ^ p ^ k = 1
        rw [hm, ← pow_mul, mul_comm, pow_mul,
          orderOf_dvd_iff_pow_eq_one.mp ((orderOf_gen p).dvd.trans (dvd_pow_self p (by omega))), one_pow]
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg, card_semi] at h2
    exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2) (by omega)
  · exact h (isMulCommutative_iff.mp IsCyclic.isMulCommutative)

/-- **Recognition**: a group of this kind is isomorphic to `C_{p^k} ⋊ C_p`, if both are commutative or both are not. -/
theorem IsMaxCyclic.nonempty_mulEquiv {x : Q} (h : IsMaxCyclic p k x) (hφ : IsMaxCyclic p k (semiGen φ))
    (hQ : (∀ a b : Cyc (p ^ k) ⋊[φ] Cyc p, a * b = b * a) ↔ ∀ a b : Q, a * b = b * a) :
    Nonempty (Q ≃* Cyc (p ^ k) ⋊[φ] Cyc p) := by
  have hp : p.Prime := Fact.out
  let X : Cyc (p ^ k) := Multiplicative.ofAdd 1
  let Y : Cyc p := Multiplicative.ofAdd 1
  have hY : (SemidirectProduct.inr Y : Cyc (p ^ k) ⋊[φ] Cyc p) ∉ Subgroup.zpowers (semiGen φ) := by
    rintro ⟨i, hi⟩
    have h1 := congrArg SemidirectProduct.rightHom hi
    change SemidirectProduct.rightHom (semiGen φ ^ i) = SemidirectProduct.rightHom (SemidirectProduct.inr Y) at h1
    rw [map_zpow, SemidirectProduct.rightHom_inl, one_zpow, SemidirectProduct.rightHom_inr] at h1
    exact one_ne_zero (α := ZMod p) (congrArg Multiplicative.toAdd h1).symm
  obtain ⟨y, j, hy, hyp, h1, h2⟩ := hφ.exists_compl_of_commutator h hQ hY
  let f : Cyc (p ^ k) →* Q := cycLift x (h.order ▸ pow_orderOf_eq_one x)
  let g : Cyc p →* Q := cycLift y hyp
  have hf : f X = x := cycLift_gen _
  have hg : g Y = y := cycLift_gen _
  have hφX : φ Y X = (X ^ p ^ (k - 1)) ^ j * X := by
    refine SemidirectProduct.inl_injective (φ := φ) ?_
    rw [SemidirectProduct.inl_aut, map_mul, map_zpow, map_pow, ← h1, commutatorElement_def, inv_mul_cancel_right, map_inv]
  have hstep : ∀ n, f (φ Y n) = y * f n * y⁻¹ := fun n => by
    obtain ⟨m, rfl⟩ := cyc_eq_pow n
    rw [map_pow, map_pow, map_pow, ← conj_pow]
    refine congrArg (· ^ m) ?_
    change f (φ Y X) = y * f X * y⁻¹
    rw [hφX, map_mul, map_zpow, map_pow, hf, ← h2, commutatorElement_def, inv_mul_cancel_right]
  have hcompat : ∀ c, f.comp (φ c).toMonoidHom = (MulAut.conj (g c)).toMonoidHom.comp f := fun c => by
    obtain ⟨m, rfl⟩ := cyc_eq_pow c
    refine MonoidHom.ext fun n => ?_
    change f (φ (Y ^ m) n) = g (Y ^ m) * f n * (g (Y ^ m))⁻¹
    rw [map_pow, map_pow, hg]
    induction m generalizing n with
    | zero => simp
    | succ m ih => rw [pow_succ', MulAut.mul_apply, hstep, ih, pow_succ']; group
  let F := SemidirectProduct.lift f g hcompat
  have hF : Function.Surjective F := MonoidHom.range_eq_top.mp <|
    h.eq_top hy ⟨SemidirectProduct.inl X, by rw [SemidirectProduct.lift_inl, hf]⟩
      ⟨SemidirectProduct.inr Y, by rw [SemidirectProduct.lift_inr, hg]⟩
  have := hφ.finite
  exact ⟨(MulEquiv.ofBijective F ((Nat.bijective_iff_surjective_and_card F).mpr ⟨hF, hφ.card.trans h.card.symm⟩)).symm⟩

end Model
end SkewBraces
