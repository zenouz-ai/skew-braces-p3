import SkewBraces.OrderP3
import SkewBraces.GroupsP3
import SkewBraces.Invariance

set_option linter.style.header false

/-!
# Theorem A: both tables of the thesis as one theorem

For `p > 3`, groups `G` and `N` of order `p³` have unique types, and the counts `ẽ(G, N)` and
`e(G, N)` are the corresponding entries of the two tables.
-/

namespace SkewBraces.OrderP3

/-! ## The five types -/
/-- Names for the five groups of order `p³`, `p` odd. -/
inductive P3Type | cp3 | cp2xCp | cpCubed | m1 | m2
  deriving DecidableEq

/-- `G` is isomorphic to the group with the given name. -/
def P3Type.IsType (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] : P3Type → Prop
  | cp3 => Nonempty (G ≃* Cp3 p)
  | cp2xCp => Nonempty (G ≃* Cp2xCp p)
  | cpCubed => Nonempty (G ≃* CpCubed p)
  | m1 => Nonempty (G ≃* M1 p)
  | m2 => Nonempty (G ≃* M2 p)

variable (p : ℕ) [Fact p.Prime]

/-- `|Aut|` of the standard group of each type. -/
private def autOrder : P3Type → ℕ
  | .cp3 => p ^ 2 * (p - 1)
  | .cp2xCp => p ^ 3 * (p - 1) ^ 2
  | .cpCubed => (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2)
  | .m1 => p ^ 3 * (p - 1) * (p ^ 2 - 1)
  | .m2 => p ^ 3 * (p - 1)

private lemma card_mulAut_of_isType (hp : 2 < p) {G : Type*} [Group G] {s : P3Type}
    (hs : s.IsType p G) : Nat.card (MulAut G) = autOrder p s := by
  cases s <;> obtain ⟨e⟩ := hs <;> rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exacts [card_mulAutCp3 p, card_mulAut_Cp2xCp p, card_mulAut_CpCubed p,
    card_mulAut_M1 p hp, card_mulAut_M2 p hp]

private lemma autOrder_injective (hp : 2 < p) : Function.Injective (autOrder p) := by
  have hp1 : 1 < p := by omega
  have h01 : autOrder p .cp3 < autOrder p .m2 :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp1 (by decide)) (Nat.sub_pos_of_lt hp1)
  have h12 : autOrder p .m2 < autOrder p .cp2xCp := by
    have : p - 1 < (p - 1) ^ 2 := by
      have h2 : 2 ≤ p - 1 := by omega
      nlinarith
    exact Nat.mul_lt_mul_of_pos_left this (pow_pos (Nat.Prime.pos Fact.out) _)
  have h23 : autOrder p .cp2xCp < autOrder p .m1 := by
    have h : p - 1 < p ^ 2 - 1 :=
      Nat.sub_lt_sub_right hp1.le (by simpa using Nat.pow_lt_pow_right hp1 (by decide : 1 < 2))
    have : (p - 1) ^ 2 < (p - 1) * (p ^ 2 - 1) := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by simpa [pow_two] using h) (Nat.sub_pos_of_lt hp1)
    simp only [autOrder]
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left this (pow_pos (Nat.Prime.pos Fact.out) _)
  have hGL : autOrder p .cpCubed =
      p ^ 3 * (p - 1) * (p ^ 2 - 1) * (p ^ 3 - 1) := by
    have h1 : p ^ 3 - p = p * (p ^ 2 - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ']
    have h2 : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ]
    simp only [autOrder, h1, h2]
    ring
  have h34 : autOrder p .m1 < autOrder p .cpCubed := by
    rw [hGL]
    have hpos : 0 < autOrder p .m1 := by
      have : 0 < p - 1 := Nat.sub_pos_of_lt hp1
      have : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) hp1)
      have : 0 < p ^ 3 := pow_pos (Nat.Prime.pos Fact.out) _
      simp only [autOrder]
      positivity
    have h1 : 1 < p ^ 3 - 1 := by
      have : 8 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ p) 3
      omega
    exact lt_mul_of_one_lt_right hpos h1
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h04 := h03.trans h34
  have h13 := h12.trans h23
  have h14 := h13.trans h34
  have h24 := h23.trans h34
  intro s t hst
  cases s <;> cases t <;> first
    | rfl
    | exact (h01.ne hst).elim | exact (h01.ne' hst).elim
    | exact (h02.ne hst).elim | exact (h02.ne' hst).elim
    | exact (h03.ne hst).elim | exact (h03.ne' hst).elim
    | exact (h04.ne hst).elim | exact (h04.ne' hst).elim
    | exact (h12.ne hst).elim | exact (h12.ne' hst).elim
    | exact (h13.ne hst).elim | exact (h13.ne' hst).elim
    | exact (h14.ne hst).elim | exact (h14.ne' hst).elim
    | exact (h23.ne hst).elim | exact (h23.ne' hst).elim
    | exact (h24.ne hst).elim | exact (h24.ne' hst).elim
    | exact (h34.ne hst).elim | exact (h34.ne' hst).elim

/-- The five groups are pairwise non-isomorphic: a group has at most one type. -/
theorem P3Type.IsType.unique (hp : 2 < p) {G : Type*} [Group G] {s t : P3Type}
    (hs : s.IsType p G) (ht : t.IsType p G) : s = t :=
  autOrder_injective p hp <|
    (card_mulAut_of_isType p hp hs).symm.trans (card_mulAut_of_isType p hp ht)

/-- For odd `p`, every group of order `p³` has exactly one of the five types. -/
theorem existsUnique_isType (hp : 2 < p) {G : Type*} [Group G] (hG : Nat.card G = p ^ 3) :
    ∃! t : P3Type, t.IsType p G := by
  have h : ∃ t : P3Type, t.IsType p G := by
    rcases mulEquiv_of_card_eq_prime_cube p hp hG with h | h | h | h | h
    exacts [⟨.cp3, h⟩, ⟨.cp2xCp, h⟩, ⟨.cpCubed, h⟩, ⟨.m1, h⟩, ⟨.m2, h⟩]
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht, fun s hs => hs.unique p hp ht⟩

/-! ## The tables and Theorem A -/
/-- Thesis Theorem 1.2: the number `ẽ(G, N)` of skew braces, for the types of `G` and of `N`. -/
def skewBraceTable (p : ℕ) : P3Type → P3Type → ℕ
  | .cp3, .cp3 => 3
  | .cp2xCp, .cp2xCp => 9
  | .m2, .cp2xCp => 4 * p + 1
  | .cp2xCp, .m2 => 4 * p + 1
  | .m2, .m2 => 4 * p ^ 2 - 3 * p - 1
  | .cpCubed, .cpCubed => 5
  | .m1, .cpCubed => 2 * p + 1
  | .cpCubed, .m1 => 2 * p + 1
  | .m1, .m1 => 2 * p ^ 2 - p + 3
  | _, _ => 0

/-- Thesis Theorem 1.1: the number `e(G, N)` of Hopf–Galois structures, for the types of `G` and of `N`. -/
def hopfGaloisTable (p : ℚ) : P3Type → P3Type → ℚ
  | .cp3, .cp3 => p ^ 2
  | .cp2xCp, .cp2xCp => (2 * p - 1) * p ^ 2
  | .m2, .cp2xCp => (2 * p - 1) * p ^ 2
  | .cp2xCp, .m2 => (2 * p - 1) * (p - 1) * p ^ 2
  | .m2, .m2 => (2 * p - 1) * (p - 1) * p ^ 2
  | .cpCubed, .cpCubed => (p ^ 4 + p ^ 3 - 1) * p ^ 2
  | .m1, .cpCubed => (p ^ 2 + p - 1) * p ^ 2
  | .cpCubed, .m1 => (p ^ 3 - 1) * (p ^ 2 + p - 1) * p ^ 2
  | .m1, .m1 => (2 * p ^ 3 - 3 * p + 1) * p ^ 2
  | _, _ => 0

variable {p}

/-- Both tables, for groups of known types. -/
theorem table_of_isType (hp : 3 < p) {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
    {s t : P3Type} (hs : s.IsType p G) (ht : t.IsType p N) :
    eTilde G N = skewBraceTable p s t ∧ hgsCount G N = hopfGaloisTable p s t := by
  have hp2 : 2 < p := by omega
  -- A group of type `s` is not isomorphic to the group with another name.
  have ne : ∀ {r : P3Type}, s ≠ r → ¬ r.IsType p G := fun h hr => h (hs.unique p hp2 hr)
  have ne3 : s ≠ .cp3 → IsEmpty (G ≃* Cp3 p) := fun h => not_nonempty_iff.mp (ne h)
  cases t <;> obtain ⟨f⟩ := ht <;>
    rw [eTilde_congr (MulEquiv.refl G) f, hgsCount_congr (MulEquiv.refl G) f] <;> cases s
  all_goals first
    | exact ⟨eTilde_eq_zero_Cp3 p hp (ne3 (by decide)), hgsCount_eq_zero_Cp3 p hp (ne3 (by decide))⟩
    | exact ⟨eTilde_eq_zero_Cp2xCp p hp (ne (r := .cp2xCp) (by decide)) (ne (r := .m2) (by decide)),
        hgsCount_eq_zero_Cp2xCp p hp (ne (r := .cp2xCp) (by decide)) (ne (r := .m2) (by decide))⟩
    | exact ⟨eTilde_eq_zero_M2 p hp (ne (r := .cp2xCp) (by decide)) (ne (r := .m2) (by decide)),
        hgsCount_eq_zero_M2 p hp (ne (r := .cp2xCp) (by decide)) (ne (r := .m2) (by decide))⟩
    | exact ⟨eTilde_eq_zero_CpCubed p hp (ne (r := .cpCubed) (by decide)) (ne (r := .m1) (by decide)),
        hgsCount_eq_zero_CpCubed p hp (ne (r := .cpCubed) (by decide)) (ne (r := .m1) (by decide))⟩
    | exact ⟨eTilde_eq_zero_M1 p hp (ne (r := .cpCubed) (by decide)) (ne (r := .m1) (by decide)),
        hgsCount_eq_zero_M1 p hp (ne (r := .cpCubed) (by decide)) (ne (r := .m1) (by decide))⟩
    | (obtain ⟨g⟩ := hs
       rw [eTilde_congr g (MulEquiv.refl _), hgsCount_congr g (MulEquiv.refl _)]
       first
         | exact ⟨eTilde_Cp3_Cp3 p hp, hgs_Cp3_Cp3 p hp⟩
         | exact ⟨eTilde_Cp2xCp_Cp2xCp p hp, hgs_Cp2xCp_Cp2xCp p hp⟩
         | exact ⟨eTilde_M2_Cp2xCp p hp, hgs_M2_Cp2xCp p hp⟩
         | exact ⟨eTilde_Cp2xCp_M2 p hp, hgs_Cp2xCp_M2 p hp⟩
         | exact ⟨eTilde_M2_M2 p hp, hgs_M2_M2 p hp⟩
         | exact ⟨eTilde_CpCubed_CpCubed p hp, hgs_CpCubed_CpCubed p hp⟩
         | exact ⟨eTilde_M1_CpCubed p hp, hgs_M1_CpCubed p hp⟩
         | exact ⟨eTilde_CpCubed_M1 p hp, hgs_CpCubed_M1 p hp⟩
         | exact ⟨eTilde_M1_M1 p hp, hgs_M1_M1 p hp⟩)

/-- **Theorem A** (thesis Theorems 1.1 and 1.2). Let `p > 3`. Groups `G` and `N` of order `p³` have unique types `s` and
`t`, and `ẽ(G, N)` and `e(G, N)` are the entries `(s, t)` of the two tables. -/
theorem main_table (hp : 3 < p) (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]
    (hG : Nat.card G = p ^ 3) (hN : Nat.card N = p ^ 3) :
    ∃ s t : P3Type, (∀ r, r.IsType p G ↔ r = s) ∧ (∀ r, r.IsType p N ↔ r = t) ∧
      eTilde G N = skewBraceTable p s t ∧ hgsCount G N = hopfGaloisTable p s t := by
  obtain ⟨s, hs, hs'⟩ := existsUnique_isType p (by omega) hG
  obtain ⟨t, ht, ht'⟩ := existsUnique_isType p (by omega) hN
  exact ⟨s, t, fun r => ⟨hs' r, fun h => h ▸ hs⟩, fun r => ⟨ht' r, fun h => h ▸ ht⟩, table_of_isType hp hs ht⟩

/-! ## The symmetry, read from the tables (a check of the corollary, not an explanation) -/
/-- `ẽ(G, N) = ẽ(N, G)` for groups of order `p³`, `p > 3`. -/
theorem eTilde_symm (hp : 3 < p) (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]
    (hG : Nat.card G = p ^ 3) (hN : Nat.card N = p ^ 3) : eTilde G N = eTilde N G := by
  obtain ⟨s, hs, -⟩ := existsUnique_isType p (by omega) hG
  obtain ⟨t, ht, -⟩ := existsUnique_isType p (by omega) hN
  rw [(table_of_isType hp hs ht).1, (table_of_isType hp ht hs).1]
  cases s <;> cases t <;> rfl
/-- `|Aut N| e(G, N) = |Aut G| e(N, G)` for groups of order `p³`, `p > 3`. -/
theorem hgsCount_symm (hp : 3 < p) (G N : Type*) [Group G] [Finite G] [Group N] [Finite N]
    (hG : Nat.card G = p ^ 3) (hN : Nat.card N = p ^ 3) :
    Nat.card (MulAut N) * hgsCount G N = Nat.card (MulAut G) * hgsCount N G := by
  obtain ⟨s, hs, -⟩ := existsUnique_isType p (by omega) hG
  obtain ⟨t, ht, -⟩ := existsUnique_isType p (by omega) hN
  have hp2 : 2 < p := by omega
  rw [(table_of_isType hp hs ht).2, (table_of_isType hp ht hs).2,
    card_mulAut_of_isType p hp2 ht, card_mulAut_of_isType p hp2 hs]
  cases s <;> cases t <;> simp only [autOrder, hopfGaloisTable]
  all_goals
    push_cast [Nat.cast_sub (show 1 ≤ p by omega),
      Nat.cast_sub (show 1 ≤ p ^ 2 from (Nat.one_lt_pow (by decide) (by omega : 1 < p)).le),
      Nat.cast_sub (show p ≤ p ^ 3 from Nat.le_self_pow (by decide) _),
      Nat.cast_sub (show p ^ 2 ≤ p ^ 3 from Nat.pow_le_pow_right (by omega) (by decide)),
      Nat.cast_sub (show 1 ≤ p ^ 3 from (Nat.one_lt_pow (by decide) (by omega : 1 < p)).le)]
    ring

end SkewBraces.OrderP3
