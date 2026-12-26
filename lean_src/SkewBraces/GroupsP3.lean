import SkewBraces.RecognitionM1

set_option linter.style.header false
set_option linter.style.haveILetI false

/-!
# Groups of order `p³`

Every group of order `p³` for an odd prime `p` is isomorphic to one of
`C_{p³}`, `C_{p²} × C_p`, `C_p³`, `M₁` or `M₂`.
-/

namespace SkewBraces.OrderP3

open scoped commutatorElement

variable (p : ℕ) [Fact p.Prime]

private theorem commutator_pow_prime {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (a b : H) : ⁅a, b⁆ ^ p = 1 := by
  by_cases hnc : ¬ ∀ x y : H, x * y = y * x
  · have := pow_card_eq_one' (G := Subgroup.center H)
      (x := ⟨⁅a, b⁆, commutator_mem_center p hcard a b⟩)
    rw [card_center_eq_prime p hcard hnc] at this
    exact Subtype.ext_iff.mp this
  · push Not at hnc
    simp [commutatorElement_eq_one_iff_mul_comm.mpr (hnc a b)]

private theorem commute_of_mem_center {H : Type*} [Group H] {c : H}
    (hc : c ∈ Subgroup.center H) (x : H) : Commute c x :=
  ((Subgroup.mem_center_iff.mp hc) x).symm

/-- `(ab)^n = a^n b^n [b,a]^(n(n-1)/2)`, if the commutator is central. -/
theorem mul_pow_of_commutator_central {H : Type*} [Group H] {a b : H}
    (hc : ⁅b, a⁆ ∈ Subgroup.center H) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ n.choose 2 := by
  let c := ⁅b, a⁆
  have hcc : ∀ x, Commute c x := commute_of_mem_center hc
  have hba : b * a = c * a * b := by simp [c, commutatorElement_def, mul_assoc]
  have hbn : ∀ m, b ^ m * a = c ^ m * a * b ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hbc : b * c ^ m = c ^ m * b := ((hcc b).pow_left m).eq.symm
      calc
        b ^ (m + 1) * a = b * (b ^ m * a) := by simp [pow_succ', mul_assoc]
        _ = b * (c ^ m * a * b ^ m) := by rw [ih]
        _ = (b * c ^ m) * a * b ^ m := by simp [mul_assoc]
        _ = (c ^ m * b) * a * b ^ m := by rw [hbc]
        _ = c ^ m * (b * a) * b ^ m := by simp [mul_assoc]
        _ = c ^ m * (c * a * b) * b ^ m := by rw [hba]
        _ = c ^ (m + 1) * a * b ^ (m + 1) := by
              have hcc' : c * c ^ m = c ^ m * c := ((hcc c).pow_left m).eq.symm
              have hbb : b * b ^ m = b ^ m * b := (Commute.pow_left (Commute.refl b) m).eq.symm
              simp [pow_succ', mul_assoc, hcc', hbb]
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    have hca : c ^ n.choose 2 * a = a * c ^ n.choose 2 := ((hcc a).pow_left _).eq
    have hca' : c ^ n * a = a * c ^ n := ((hcc a).pow_left _).eq
    have hcb : c ^ n.choose 2 * b ^ n = b ^ n * c ^ n.choose 2 := ((hcc (b ^ n)).pow_left _).eq
    calc
      (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := pow_succ _ _
      _ = a ^ n * b ^ n * c ^ n.choose 2 * (a * b) := by rw [ih]
      _ = a ^ n * b ^ n * (c ^ n.choose 2 * a) * b := by simp [mul_assoc]
      _ = a ^ n * b ^ n * (a * c ^ n.choose 2) * b := by rw [hca]
      _ = a ^ n * (b ^ n * a) * c ^ n.choose 2 * b := by simp [mul_assoc]
      _ = a ^ n * (c ^ n * a * b ^ n) * c ^ n.choose 2 * b := by rw [hbn]
      _ = a ^ n * (c ^ n * a) * (b ^ n * c ^ n.choose 2) * b := by simp [mul_assoc]
      _ = a ^ n * (a * c ^ n) * (b ^ n * c ^ n.choose 2) * b := by rw [hca']
      _ = a ^ (n + 1) * c ^ n * b ^ n * c ^ n.choose 2 * b := by simp [pow_succ, mul_assoc]
      _ = a ^ (n + 1) * c ^ n * (b ^ n * c ^ n.choose 2) * b := by simp [mul_assoc]
      _ = a ^ (n + 1) * c ^ n * (c ^ n.choose 2 * b ^ n) * b := by rw [← hcb]
      _ = a ^ (n + 1) * (c ^ n * c ^ n.choose 2) * (b ^ n * b) := by simp [mul_assoc]
      _ = a ^ (n + 1) * b ^ (n + 1) * c ^ (n + n.choose 2) := by
            have hcb' : c ^ (n + n.choose 2) * b ^ (n + 1) =
                b ^ (n + 1) * c ^ (n + n.choose 2) := ((hcc (b ^ (n + 1))).pow_left _).eq
            rw [← pow_add, ← pow_succ, mul_assoc, hcb', ← mul_assoc]
      _ = a ^ (n + 1) * b ^ (n + 1) * ⁅b, a⁆ ^ (n + 1).choose 2 := by rw [hch]

private theorem mul_pow_prime (hp : 2 < p) {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (a b : H) : (a * b) ^ p = a ^ p * b ^ p := by
  have hform := mul_pow_of_commutator_central (commutator_mem_center p hcard b a) p
  obtain ⟨t, ht⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  rw [hform, ht, pow_mul, commutator_pow_prime p hcard b a, one_pow, mul_one]

private theorem pow_p2_eq_one_of_no_cube {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hnocube : ¬ ∃ g : H, orderOf g = p ^ 3) (x : H) : x ^ p ^ 2 = 1 := by
  have hx : x ^ p ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one'
  by_contra hne
  exact hnocube ⟨x, orderOf_eq_prime_pow (n := 2) hne hx⟩

/-- Every group of order `p³` for odd `p` is isomorphic to one of the five standard groups. -/
theorem mulEquiv_of_card_eq_prime_cube (hp : 2 < p) {G : Type*} [Group G]
    (hG : Nat.card G = p ^ 3) :
    Nonempty (G ≃* Cp3 p) ∨ Nonempty (G ≃* Cp2xCp p) ∨ Nonempty (G ≃* CpCubed p) ∨
      Nonempty (G ≃* M1 p) ∨ Nonempty (G ≃* M2 p) := by
  haveI := finite_of_card_p3 p hG
  by_cases hcube : ∃ g : G, orderOf g = p ^ 3
  · obtain ⟨g, hg⟩ := hcube
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg, hG])
    haveI : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩
    exact Or.inl ⟨mulEquivOfCyclicCardEq (hG.trans (card_Cp3 p).symm)⟩
  · by_cases hexp : ∀ a : G, a ^ p = 1
    · by_cases hcomm : ∀ a b : G, a * b = b * a
      · exact Or.inr <| Or.inr <| Or.inl <| nonempty_mulEquiv_CpCubed p hG hcomm hexp
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <|
          nonempty_mulEquiv_M1_of_exponent p hG hcomm hexp
    · push Not at hexp
      obtain ⟨g, hgp⟩ := hexp
      have hg2 : g ^ p ^ 2 = 1 := pow_p2_eq_one_of_no_cube p hG hcube g
      have hord : orderOf g = p ^ 2 := orderOf_eq_prime_pow (n := 1) (by simpa using hgp) hg2
      have hidx : (Subgroup.zpowers g).index = p := by
        have hmul := (Subgroup.zpowers g).card_mul_index
        rw [Nat.card_zpowers, hord, hG] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos 2)
          (hmul.trans (by ring))
      haveI hN : (Subgroup.zpowers g).Normal :=
        Subgroup.normal_of_index_eq_minFac_card <| by
          rw [hidx, hG, Nat.Prime.pow_minFac (Fact.out : p.Prime) (by decide)]
      obtain ⟨a, ha⟩ : ∃ a : G, a ∉ Subgroup.zpowers g := by
        by_contra h
        push Not at h
        have htop : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).2 h
        have : p ^ 2 = p ^ 3 := by
          rw [← hord, ← Nat.card_zpowers, htop, Subgroup.card_top, hG]
        exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by decide : 2 < 3)).ne this
      have hap_mem : a ^ p ∈ Subgroup.zpowers g := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        have hcardQ : Nat.card (G ⧸ Subgroup.zpowers g) = p := by
          rw [← Subgroup.index_eq_card, hidx]
        change QuotientGroup.mk' (Subgroup.zpowers g) (a ^ p) = 1
        rw [map_pow, ← hcardQ]
        exact pow_card_eq_one'
      have hap_p : (a ^ p) ^ p = 1 := by
        rw [← pow_mul, ← sq]
        exact pow_p2_eq_one_of_no_cube p hG hcube a
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hap_mem
      have hmp : g ^ (m * p) = 1 := by
        rw [zpow_mul, hm, zpow_natCast]
        exact hap_p
      have hdvdm : (p : ℤ) ∣ m := by
        have : (p ^ 2 : ℤ) ∣ m * p := by
          rw [← Nat.cast_pow, ← hord, orderOf_dvd_iff_zpow_eq_one]
          exact hmp
        have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        exact (mul_dvd_mul_iff_right hp0).mp (by simpa [sq, mul_comm] using this)
      obtain ⟨k, hk⟩ := hdvdm
      have hapow : a ^ p = (g ^ k) ^ p := by
        rw [← hm, hk, mul_comm, zpow_mul, zpow_natCast]
      let h := a * (g ^ k)⁻¹
      have hh_not : h ∉ Subgroup.zpowers g := by
        intro hh
        exact ha (by
          simpa [h, mul_assoc] using
            mul_mem hh (zpow_mem (Subgroup.mem_zpowers g) k))
      have hhp : h ^ p = 1 := by
        dsimp [h]
        rw [mul_pow_prime p hp hG, hapow, inv_pow, mul_inv_cancel]
      have hconj_mem : h * g * h⁻¹ ∈ Subgroup.zpowers g :=
        hN.conj_mem g (Subgroup.mem_zpowers g) h
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
      let n := (z % ((p ^ 2 : ℕ) : ℤ)).toNat
      have hn : h * g * h⁻¹ = g ^ n := by
        rw [← hz, ← zpow_mod_orderOf, hord]
        have hnn : 0 ≤ z % ((p ^ 2 : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
        change g ^ (z % ((p ^ 2 : ℕ) : ℤ)) = g ^ n
        rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
      have hn0 : n ≠ 0 := by
        intro hn0
        have : h * g * h⁻¹ = 1 := by rw [hn, hn0, pow_zero]
        have hg1 : g = 1 := by
          have := congrArg (fun x ↦ h⁻¹ * x * h) this
          simpa [mul_assoc] using this
        exact hgp (by simp [hg1])
      have hgpn : (g ^ n * g⁻¹) ^ p = 1 := by
        simpa [hn, commutatorElement_def] using commutator_pow_prime p hG h g
      have hnpos : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      have hpow : g ^ ((n - 1) * p) = 1 := by
        have : g ^ n * g⁻¹ = g ^ (n - 1) := by
          calc
            g ^ n * g⁻¹ = g ^ (n - 1 + 1) * g⁻¹ := by rw [Nat.sub_add_cancel hnpos]
            _ = g ^ (n - 1) * g * g⁻¹ := by rw [pow_succ]
            _ = g ^ (n - 1) := by simp
        rw [this] at hgpn
        rwa [← pow_mul] at hgpn
      have hdivj : p ∣ n - 1 := by
        have : p ^ 2 ∣ (n - 1) * p := by
          rwa [← hord, orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_of_mul_dvd_mul_right (Fact.out : p.Prime).pos
          (by simpa [sq, mul_comm] using this)
      obtain ⟨j, hj⟩ := hdivj
      have hconj : h * g * h⁻¹ = g ^ (1 + j * p) := by
        rw [hn]
        have : n = 1 + j * p := by
          rw [mul_comm, ← hj, Nat.add_comm, Nat.sub_add_cancel hnpos]
        rw [this]
      have hgen : Subgroup.closure ({g, h} : Set G) = ⊤ := by
        let K := Subgroup.closure ({g, h} : Set G)
        have hle : Subgroup.zpowers g ≤ K := by
          rw [Subgroup.zpowers_eq_closure, Subgroup.closure_le]
          exact Set.singleton_subset_iff.mpr (Subgroup.subset_closure (by simp))
        have hlt : Subgroup.zpowers g < K :=
          lt_of_le_of_ne hle fun heq ↦ hh_not (heq ▸ Subgroup.subset_closure (by simp))
        have hdvd : Nat.card K ∣ p ^ 3 := hG ▸ Subgroup.card_subgroup_dvd_card K
        have hgt : p ^ 2 < Nat.card K := by
          simpa [Nat.card_zpowers, hord] using Subgroup.card_lt_of_lt hlt
        have hcardK : Nat.card K = p ^ 3 := by
          rcases (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd with ⟨t, ht, hKt⟩
          have : 2 < t := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp (hKt ▸ hgt)
          have : t = 3 := le_antisymm ht (by omega)
          rw [hKt, this]
        exact Subgroup.eq_top_of_card_eq _ (hcardK.trans hG.symm)
      by_cases hdj : p ∣ j
      · have hcomm : h * g = g * h := by
          have : g ^ (1 + j * p) = g := by
            obtain ⟨t, ht⟩ := hdj
            have hjpow : j * p = p ^ 2 * t := by rw [ht, sq, mul_right_comm]
            rw [pow_add, pow_one, hjpow, pow_mul, hg2, one_pow, mul_one]
          rw [← mul_inv_eq_iff_eq_mul, hconj, this]
        exact Or.inr <| Or.inl <| nonempty_mulEquiv_Cp2xCp p hG hg2 hhp hcomm hgen
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          nonempty_mulEquiv_M2_of_not_dvd p hG hdj hg2 hhp hconj hgen

end SkewBraces.OrderP3
