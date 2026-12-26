import SkewBraces.Recognition

set_option linter.style.header false
set_option linter.style.haveILetI false

/-!
# Recognition of `C_p³` and `M₁`

Presentations of the elementary abelian group and the Heisenberg group of order `p³`,
the exponent of `M₁` for odd `p`, and the order of `Aut(M₁)`.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A group of order `p³` is finite. -/
theorem finite_of_card_p3 {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) : Finite H :=
  Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)

private theorem eq_pow_of_dvd_of_pow_lt {n m c : ℕ} (hm : m + 1 = n)
    (hdvd : c ∣ p ^ n) (hgt : p ^ m < c) : c = p ^ n := by
  rcases (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd with ⟨k, hk, rfl⟩
  have : m < k := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hgt
  have : k = n := le_antisymm hk (by omega)
  rw [this]

private def cycLift {H : Type*} [Group H] {n : ℕ} [NeZero n] (g : H)
    (hg : g ^ n = 1) : Cyc n →* H where
  toFun a := g ^ (toAdd a).val
  map_one' := by
    change g ^ (0 : ZMod n).val = 1
    simp
  map_mul' a b := by
    change g ^ (toAdd a + toAdd b).val = g ^ (toAdd a).val * g ^ (toAdd b).val
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_mod _ _) hg

private theorem cycLift_gen {H : Type*} [Group H] {n : ℕ} [NeZero n] [Fact n.Prime] {g : H}
    (hg : g ^ n = 1) : cycLift g hg (ofAdd 1) = g := by
  change g ^ (1 : ZMod n).val = g
  rw [ZMod.val_one'', pow_one]
  exact (Fact.out : n.Prime).ne_one

private theorem surjective_of_generators3 {A H : Type*} [Group A] [Group H] (f : A →* H)
    {g h k : H} (hg : g ∈ f.range) (hh : h ∈ f.range) (hk : k ∈ f.range)
    (hgen : Subgroup.closure {g, h, k} = ⊤) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hgen, Subgroup.closure_le, Set.insert_subset_iff, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨hg, hh, hk⟩

private noncomputable def equivOfSurjective {A H : Type*} [Group A] [Group H] (f : A →* H)
    (hf : Function.Surjective f) (hcard : Nat.card A = Nat.card H)
    (hpos : Nat.card H ≠ 0) : H ≃* A := by
  letI : Finite A := Nat.finite_of_card_ne_zero (hcard ▸ hpos)
  exact (MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩)).symm

private theorem equivOfSurjective_symm_apply {A H : Type*} [Group A] [Group H] (f : A →* H)
    (hf : Function.Surjective f) (hcard : Nat.card A = Nat.card H)
    (hpos : Nat.card H ≠ 0) (a : A) :
    (equivOfSurjective f hf hcard hpos).symm a = f a := by
  dsimp [equivOfSurjective]
  rfl

private theorem card_closure_pair {H : Type*} [Group H] [Finite H] {a b : H}
    (ha : a ^ p = 1) (hb : b ^ p = 1) (hcomm : a * b = b * a) (hb' : b ∉ Subgroup.zpowers a)
    (ha1 : a ≠ 1) : Nat.card (Subgroup.closure ({a, b} : Set H)) = p ^ 2 := by
  let f : Cyc p × Cyc p →* H :=
    (cycLift a ha).noncommCoprod (cycLift b hb) fun u v ↦
      (show Commute a b from hcomm).pow_pow _ _
  have hfa : f (ofAdd 1, 1) = a := by
    change cycLift a ha (ofAdd 1) * cycLift b hb 1 = a
    rw [cycLift_gen, map_one, mul_one]
  have hfb : f (1, ofAdd 1) = b := by
    change cycLift a ha 1 * cycLift b hb (ofAdd 1) = b
    rw [map_one, cycLift_gen, one_mul]
  have hle : Subgroup.closure ({a, b} : Set H) ≤ f.range := by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, hfa⟩, ⟨_, hfb⟩⟩
  have hge : f.range ≤ Subgroup.closure ({a, b} : Set H) := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change cycLift a ha u * cycLift b hb v ∈ _
    exact Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
  have hrange : f.range = Subgroup.closure ({a, b} : Set H) := le_antisymm hge hle
  have hza : Nat.card (Subgroup.zpowers a) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime ha ha1]
  have hlt : Subgroup.zpowers a < f.range := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [Subgroup.zpowers_le]
      exact ⟨(ofAdd 1, 1), hfa⟩
    · intro heq
      exact hb' (heq ▸ ⟨(1, ofAdd 1), hfb⟩)
  have hcardf : Nat.card (Cyc p × Cyc p) = p ^ 2 := by
    rw [Nat.card_prod]
    simp [Cyc, sq]
  have hdvd : Nat.card f.range ∣ p ^ 2 := hcardf ▸ Subgroup.card_range_dvd f
  have hgt : p < Nat.card f.range := by
    simpa [hza] using Subgroup.card_lt_of_lt hlt
  have hp2 : Nat.card f.range = p ^ 2 :=
    eq_pow_of_dvd_of_pow_lt p (m := 1) (by decide) hdvd (by simpa using hgt)
  rwa [← hrange]

/-- An abelian group of order `p³` and exponent `p` is isomorphic to `C_p³`. -/
theorem nonempty_mulEquiv_CpCubed {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hcomm : ∀ a b : H, a * b = b * a) (hexp : ∀ a : H, a ^ p = 1) :
    Nonempty (H ≃* CpCubed p) := by
  haveI := finite_of_card_p3 p hcard
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hnt : Nontrivial H :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact Nat.one_lt_pow (by decide) hp1)
  obtain ⟨a, ha1⟩ := exists_ne (1 : H)
  have hza : Nat.card (Subgroup.zpowers a) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime (hexp a) ha1]
  obtain ⟨b, hb⟩ : ∃ b : H, b ∉ Subgroup.zpowers a := by
    by_contra h
    push Not at h
    have htop : (Subgroup.zpowers a : Subgroup H) = ⊤ := (Subgroup.eq_top_iff' _).2 h
    have : p ^ 3 = p := by
      rw [← hcard, ← Subgroup.card_top, ← htop, hza]
    exact (show p ≠ p ^ 3 from by simpa using
      (Nat.pow_lt_pow_right hp1 (by decide : 1 < 3)).ne) this.symm
  have hpair : Nat.card (Subgroup.closure ({a, b} : Set H)) = p ^ 2 :=
    card_closure_pair p (hexp a) (hexp b) (hcomm a b) hb ha1
  obtain ⟨c, hc⟩ : ∃ c : H, c ∉ Subgroup.closure ({a, b} : Set H) := by
    by_contra h
    push Not at h
    have htop : Subgroup.closure ({a, b} : Set H) = ⊤ := (Subgroup.eq_top_iff' _).2 h
    have : p ^ 3 = p ^ 2 := by
      rw [← hcard, ← Subgroup.card_top, ← htop, hpair]
    exact (show p ^ 2 ≠ p ^ 3 from
      (Nat.pow_lt_pow_right hp1 (by decide : 2 < 3)).ne) this.symm
  let f : CpCubed p →* H :=
    { toFun := fun g ↦
        cycLift a (hexp a) g.1 * cycLift b (hexp b) g.2.1 * cycLift c (hexp c) g.2.2
      map_one' := by simp
      map_mul' := fun g h ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        set ag := cycLift a (hexp a) g.1
        set ah := cycLift a (hexp a) h.1
        set bg := cycLift b (hexp b) g.2.1
        set bh := cycLift b (hexp b) h.2.1
        set cg := cycLift c (hexp c) g.2.2
        set ch := cycLift c (hexp c) h.2.2
        calc
          ag * ah * (bg * bh) * (cg * ch)
              = ag * (ah * bg) * (bh * cg) * ch := by simp [mul_assoc]
          _ = ag * (bg * ah) * (bh * cg) * ch := by rw [hcomm ah bg]
          _ = ag * bg * (ah * (bh * (cg * ch))) := by
                simp [mul_assoc]
          _ = ag * bg * (cg * (ah * (bh * ch))) := by
                refine congrArg (fun z ↦ ag * bg * z) ?_
                calc
                  ah * (bh * (cg * ch)) = ah * bh * cg * ch := by simp [mul_assoc]
                  _ = cg * (ah * bh) * ch := by rw [hcomm (ah * bh) cg]
                  _ = cg * (ah * (bh * ch)) := by simp [mul_assoc]
        simp [mul_assoc] }
  have hfa : f (ofAdd 1, 1, 1) = a := by
    simp [f, cycLift_gen]
  have hfb : f (1, ofAdd 1, 1) = b := by
    simp [f, cycLift_gen]
  have hfc : f (1, 1, ofAdd 1) = c := by
    simp [f, cycLift_gen]
  have hle : Subgroup.closure ({a, b} : Set H) ≤ f.range := by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_, hfa⟩, ⟨_, hfb⟩⟩
  have hlt : Subgroup.closure ({a, b} : Set H) < f.range :=
    lt_of_le_of_ne hle fun heq ↦ hc (heq ▸ ⟨(1, 1, ofAdd 1), hfc⟩)
  have hcardC : Nat.card (CpCubed p) = p ^ 3 := card_CpCubed p
  have hdvd : Nat.card f.range ∣ p ^ 3 := hcardC ▸ Subgroup.card_range_dvd f
  have hgt : p ^ 2 < Nat.card f.range := by
    simpa [hpair] using Subgroup.card_lt_of_lt hlt
  have hrange : Nat.card f.range = p ^ 3 :=
    eq_pow_of_dvd_of_pow_lt p (m := 2) (by decide) hdvd hgt
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, ← Subgroup.card_eq_iff_eq_top, hrange, hcard]
  exact ⟨equivOfSurjective f hsurj (hcardC.trans hcard.symm)
    (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)⟩

private theorem conj_pow_of_comm {H : Type*} [Group H] {x t : H} (hxt : t * x = x * t) (k : ℕ) :
    t ^ k * x * (t ^ k)⁻¹ = x := by
  have hc : Commute t x := hxt
  rw [(hc.pow_left k).eq, mul_inv_cancel_right]

private theorem conj_pow_y {H : Type*} [Group H] {x y t : H}
    (hxt : t * x = x * t) (hconj : t * y * t⁻¹ = x * y) (k : ℕ) :
    t ^ k * y * (t ^ k)⁻¹ = x ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      t ^ (k + 1) * y * (t ^ (k + 1))⁻¹
          = t * (t ^ k * y * (t ^ k)⁻¹) * t⁻¹ := by
            simp [pow_succ', mul_assoc]
      _ = t * (x ^ k * y) * t⁻¹ := by rw [ih]
      _ = (t * x ^ k * t⁻¹) * (t * y * t⁻¹) := by simp [mul_assoc]
      _ = x ^ k * (x * y) := by
            have hxk : t * x ^ k * t⁻¹ = x ^ k := by
              simpa using conj_pow_of_comm (x := x ^ k)
                ((show Commute t x from hxt).pow_right k).eq 1
            rw [hxk, hconj]
      _ = x ^ (k + 1) * y := by
            simp [pow_succ, mul_assoc]

private theorem xy_pow {H : Type*} [Group H] {x y : H} (hxy : x * y = y * x) (m n : ℕ) :
    (x ^ m * y) ^ n = x ^ (m * n) * y ^ n := by
  rw [((show Commute x y from hxy).pow_left m).mul_pow, ← pow_mul]

private def xyLift {H : Type*} [Group H] {x y : H}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hxy : x * y = y * x) : Cyc p × Cyc p →* H :=
  (cycLift x hx).noncommCoprod (cycLift y hy) fun _ _ ↦
    (show Commute x y from hxy).pow_pow _ _

private theorem m1_lift_compat {H : Type*} [Group H] {x y t : H}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (ht : t ^ p = 1) (hxy : x * y = y * x)
    (hxt : t * x = x * t) (hconj : t * y * t⁻¹ = x * y) :
    ∀ g, (xyLift p hx hy hxy).comp (actM1 p g).toMonoidHom =
      (MulAut.conj (cycLift t ht g)).toMonoidHom.comp (xyLift p hx hy hxy) := by
  intro g
  apply MonoidHom.ext
  rintro ⟨a, b⟩
  let i := (toAdd a).val
  let j := (toAdd b).val
  let k := (toAdd g).val
  have hg : cycLift t ht g = t ^ k := rfl
  have hL : xyLift p hx hy hxy (a, b) = x ^ i * y ^ j := rfl
  have hact : actM1 p g (a, b) = (ofAdd (toAdd a + toAdd g * toAdd b), b) := by
    apply Prod.ext <;> simp [actM1, shearAut]
  change xyLift p hx hy hxy (actM1 p g (a, b)) =
    cycLift t ht g * xyLift p hx hy hxy (a, b) * (cycLift t ht g)⁻¹
  rw [hact, hg, hL]
  change x ^ (toAdd a + toAdd g * toAdd b).val * y ^ j =
    t ^ k * (x ^ i * y ^ j) * (t ^ k)⁻¹
  have hmod : (toAdd a + toAdd g * toAdd b).val ≡ i + k * j [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [pow_eq_pow_of_modEq hmod hx]
  have hR : t ^ k * (x ^ i * y ^ j) * (t ^ k)⁻¹ = x ^ i * (x ^ k * y) ^ j := by
    calc
      t ^ k * (x ^ i * y ^ j) * (t ^ k)⁻¹
          = (t ^ k * x ^ i * (t ^ k)⁻¹) * (t ^ k * y ^ j * (t ^ k)⁻¹) := by
            simp [mul_assoc]
      _ = x ^ i * (t ^ k * y * (t ^ k)⁻¹) ^ j := by
            rw [show t ^ k * x ^ i * (t ^ k)⁻¹ = x ^ i from
              conj_pow_of_comm (x := x ^ i) ((show Commute t x from hxt).pow_right i).eq k]
            congr 1
            simp only [← MulAut.conj_apply]
            rw [← map_pow]
      _ = x ^ i * (x ^ k * y) ^ j := by rw [conj_pow_y hxt hconj]
  rw [hR, xy_pow hxy, ← mul_assoc, ← pow_add, add_comm i]

private def m1Lift {H : Type*} [Group H] {x y t : H}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (ht : t ^ p = 1) (hxy : x * y = y * x)
    (hxt : t * x = x * t) (hconj : t * y * t⁻¹ = x * y) : M1 p →* H :=
  SemidirectProduct.lift (xyLift p hx hy hxy) (cycLift t ht)
    (m1_lift_compat p hx hy ht hxy hxt hconj)

/-- Generators of order `p` with the Heisenberg relations recognise `M₁`. -/
theorem nonempty_mulEquiv_M1 {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) {x y t : H}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (ht : t ^ p = 1) (hxy : x * y = y * x)
    (hxt : t * x = x * t) (hconj : t * y * t⁻¹ = x * y)
    (hgen : Subgroup.closure {x, y, t} = ⊤) : Nonempty (H ≃* M1 p) := by
  let f := m1Lift p hx hy ht hxy hxt hconj
  refine ⟨equivOfSurjective f (surjective_of_generators3 f ?_ ?_ ?_ hgen)
    ((card_M1 p).trans hcard.symm)
    (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)⟩
  · refine ⟨SemidirectProduct.inl (ofAdd 1, 1), ?_⟩
    dsimp [f, m1Lift]
    rw [SemidirectProduct.lift_inl]
    change cycLift x hx (ofAdd 1) * cycLift y hy 1 = x
    rw [cycLift_gen, map_one, mul_one]
  · refine ⟨SemidirectProduct.inl (1, ofAdd 1), ?_⟩
    dsimp [f, m1Lift]
    rw [SemidirectProduct.lift_inl]
    change cycLift x hx 1 * cycLift y hy (ofAdd 1) = y
    rw [map_one, cycLift_gen, one_mul]
  · exact ⟨SemidirectProduct.inr (ofAdd 1), by simp [f, m1Lift, cycLift_gen]⟩

/-- The centre of a non-abelian group of order `p³` has order `p`. -/
theorem card_center_eq_prime {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hnc : ¬ ∀ a b : H, a * b = b * a) : Nat.card (Subgroup.center H) = p := by
  haveI := finite_of_card_p3 p hcard
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow (G := H) hcard (by decide)
  have hdvd : p ^ k ∣ p ^ 3 := by
    rw [← hk, ← hcard]
    exact Subgroup.card_subgroup_dvd_card _
  have hk3 : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
  have hquot : Nat.card (H ⧸ Subgroup.center H) = p ^ (3 - k) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
    rw [hcard, hk] at hmul
    have hpow : p ^ 3 = p ^ (3 - k) * p ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk3]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos k) (hmul.symm.trans hpow)
  have hk1 : k = 1 := by
    by_contra hne
    have hdiv : Nat.card (H ⧸ Subgroup.center H) ∣ p := by
      rw [hquot]
      have : 3 - k ≤ 1 := by omega
      simpa using pow_dvd_pow p this
    haveI : IsCyclic (H ⧸ Subgroup.center H) := isCyclic_of_card_dvd_prime hdiv
    exact hnc (isMulCommutative_iff.mp (isMulCommutative_of_isCyclic_quotient_center_self H))
  rw [hk, hk1, pow_one]

/-- In a group of order `p³` every commutator is central. -/
theorem commutator_mem_center {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) (t y : H) :
    t * y * t⁻¹ * y⁻¹ ∈ Subgroup.center H := by
  by_cases hnc : ∀ a b : H, a * b = b * a
  · simp [hnc t y]
  have hZ := card_center_eq_prime p hcard hnc
  have hquot : Nat.card (H ⧸ Subgroup.center H) = p ^ 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)
    rw [hcard, hZ] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (by
      convert hmul.symm using 1
      ring)
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hquot
  have hmk : QuotientGroup.mk' (Subgroup.center H) (t * y * t⁻¹ * y⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [isMulCommutative_iff.mp hcomm
      (QuotientGroup.mk' (Subgroup.center H) t) (QuotientGroup.mk' (Subgroup.center H) y)]
    simp [mul_assoc]
  exact (QuotientGroup.eq_one_iff _).mp hmk

private theorem closure_eq_top_of_not_commute {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    {x y t : H} (hyt : y * t ≠ t * y) :
    Subgroup.closure ({x, y, t} : Set H) = ⊤ := by
  haveI := finite_of_card_p3 p hcard
  let K := Subgroup.closure ({x, y, t} : Set H)
  have hKnc : ¬ ∀ a b : K, a * b = b * a := by
    intro hcomm
    have hy : y ∈ K := Subgroup.subset_closure (by simp)
    have ht : t ∈ K := Subgroup.subset_closure (by simp)
    exact hyt (congrArg Subtype.val (hcomm ⟨y, hy⟩ ⟨t, ht⟩))
  have hdvd : Nat.card K ∣ p ^ 3 := hcard ▸ Subgroup.card_subgroup_dvd_card K
  have hcardK : Nat.card K = p ^ 3 := by
    rcases (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd with ⟨k, hk, hkcard⟩
    have hk3 : k ≤ 3 := hk
    interval_cases k
    · exact (hKnc fun a b ↦ by
        have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp (by simpa using hkcard)).1
        exact Subsingleton.elim _ _).elim
    · haveI : IsCyclic K := isCyclic_of_prime_card (by simpa using hkcard)
      exact (hKnc (isMulCommutative_iff.mp IsCyclic.isMulCommutative)).elim
    · exact (hKnc (isMulCommutative_iff.mp
        (IsPGroup.isMulCommutative_of_card_eq_prime_sq (by simpa using hkcard)))).elim
    · simpa using hkcard
  exact (Subgroup.card_eq_iff_eq_top K).mp (hcardK.trans hcard.symm)

/-- A nonabelian group of order `p³` and exponent `p` is isomorphic to `M₁`. -/
theorem nonempty_mulEquiv_M1_of_exponent {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    (hnc : ¬ ∀ a b : H, a * b = b * a) (hexp : ∀ a : H, a ^ p = 1) :
    Nonempty (H ≃* M1 p) := by
  push Not at hnc
  obtain ⟨y, t, hyt⟩ := hnc
  let x := t * y * t⁻¹ * y⁻¹
  have hxZ : x ∈ Subgroup.center H := commutator_mem_center p hcard t y
  have hxy : x * y = y * x := ((Subgroup.mem_center_iff.mp hxZ) y).symm
  have hxt : t * x = x * t := (Subgroup.mem_center_iff.mp hxZ) t
  have hconj : t * y * t⁻¹ = x * y := by
    simp [x, mul_assoc]
  exact nonempty_mulEquiv_M1 p hcard (hexp x) (hexp y) (hexp t) hxy hxt hconj
    (closure_eq_top_of_not_commute p hcard hyt)

private abbrev m1Mk (a b c : ZMod p) : M1 p :=
  ⟨(ofAdd a, ofAdd b), ofAdd c⟩

private theorem m1Mk_mul (a b c a' b' c' : ZMod p) :
    m1Mk p a b c * m1Mk p a' b' c' = m1Mk p (a + a' + c * b') (b + b') (c + c') := by
  apply SemidirectProduct.ext
  · apply Prod.ext
    · change ofAdd a * ((actM1 p (ofAdd c)) (ofAdd a', ofAdd b')).1 =
        ofAdd (a + a' + c * b')
      simp [actM1, shearAut, add_assoc]
    · change ofAdd b * ((actM1 p (ofAdd c)) (ofAdd a', ofAdd b')).2 = ofAdd (b + b')
      simp [actM1, shearAut]
  · rfl

private theorem m1Mk_pow (a b c : ZMod p) (n : ℕ) :
    m1Mk p a b c ^ n = m1Mk p ((n : ZMod p) * a + (n.choose 2 : ZMod p) * c * b)
      ((n : ZMod p) * b) ((n : ZMod p) * c) := by
  induction n with
  | zero =>
    apply SemidirectProduct.ext
    · apply Prod.ext <;> simp [m1Mk]
    · simp [m1Mk]
  | succ n ih =>
    rw [pow_succ, ih, m1Mk_mul, Nat.choose_succ_succ, Nat.choose_one_right]
    congr 1
    · push_cast
      ring
    · push_cast
      ring
    · push_cast
      ring

private theorem m1Mk_eta (g : M1 p) :
    g = m1Mk p (toAdd g.left.1) (toAdd g.left.2) (toAdd g.right) := by
  apply SemidirectProduct.ext
  · apply Prod.ext <;> simp
  · simp

/-- For odd `p`, every element of `M₁` has order dividing `p`. -/
theorem m1_pow_prime (hp : 2 < p) (g : M1 p) : g ^ p = 1 := by
  rw [m1Mk_eta p g, m1Mk_pow]
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  have hz : ((p.choose 2 : ℕ) : ZMod p) = 0 := by
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  apply SemidirectProduct.ext
  · apply Prod.ext <;> simp [hz]
  · simp

/-- The elementary abelian group and the Heisenberg group are distinct. -/
theorem isEmpty_mulEquiv_CpCubed_M1 : IsEmpty (CpCubed p ≃* M1 p) := by
  refine ⟨fun e ↦ m1_not_comm p fun a b ↦ ?_⟩
  have hc := congrArg e (mul_comm (e.symm a) (e.symm b))
  simpa only [map_mul, MulEquiv.apply_symm_apply] using hc

private abbrev m1x : M1 p := SemidirectProduct.inl (ofAdd 1, 1)
private abbrev m1y : M1 p := SemidirectProduct.inl (1, ofAdd 1)
private abbrev m1t : M1 p := SemidirectProduct.inr (ofAdd 1)

private theorem m1_coords_commute (a b c a' b' c' : ZMod p) :
    Commute (m1Mk p a b c) (m1Mk p a' b' c') ↔ b * c' = b' * c := by
  constructor
  · intro h
    have := congrArg (fun g : M1 p ↦ toAdd g.left.1) h.eq
    simp only [m1Mk_mul, m1Mk, toAdd_ofAdd] at this
    have hcb : c * b' = c' * b := add_left_cancel (by
      convert this using 1; ring)
    rw [mul_comm b c', mul_comm b' c, hcb]
  · intro h
    change m1Mk p a b c * m1Mk p a' b' c' = m1Mk p a' b' c' * m1Mk p a b c
    rw [m1Mk_mul, m1Mk_mul]
    congr 1
    · have : c * b' = c' * b := by rw [mul_comm c b', mul_comm c' b, h]
      rw [this]
      ring
    · exact add_comm _ _
    · exact add_comm _ _

private theorem m1y_eq : m1y p = m1Mk p 0 1 0 := rfl
private theorem m1t_eq : m1t p = m1Mk p 0 0 1 := rfl
private theorem m1x_eq : m1x p = m1Mk p 1 0 0 := rfl

private theorem m1y_m1t_not_commute : ¬ Commute (m1y p) (m1t p) := by
  rw [m1y_eq, m1t_eq, m1_coords_commute]
  simp

private theorem m1x_eq_commutator : m1t p * m1y p * (m1t p)⁻¹ * (m1y p)⁻¹ = m1x p := by
  have h := m1_conj_y p
  change m1t p * m1y p * (m1t p)⁻¹ = m1x p * m1y p at h
  rw [h, mul_inv_cancel_right]

private theorem m1_decomp (g : M1 p) :
    g = m1x p ^ (toAdd g.left.1).val * m1y p ^ (toAdd g.left.2).val *
      m1t p ^ (toAdd g.right).val := by
  rw [m1x_eq, m1y_eq, m1t_eq, m1Mk_pow, m1Mk_pow, m1Mk_pow, m1Mk_mul, m1Mk_mul, m1Mk_eta p g]
  simp

private theorem hom_eq_of_yt {f g : M1 p →* M1 p}
    (hy : f (m1y p) = g (m1y p)) (ht : f (m1t p) = g (m1t p)) : f = g := by
  have hx : f (m1x p) = g (m1x p) := by
    rw [← m1x_eq_commutator, map_mul, map_mul, map_mul, map_inv, map_inv, hy, ht,
      map_mul, map_mul, map_mul, map_inv, map_inv]
  apply MonoidHom.ext
  intro z
  rw [m1_decomp p z, map_mul, map_mul, map_pow, map_pow, map_pow, hx, hy, ht,
    map_mul, map_mul, map_pow, map_pow, map_pow]

private theorem m1_not_commute_of_coords {y' t' : M1 p}
    (h : ¬ Commute y' t') :
    (toAdd y'.left.2) * (toAdd t'.right) ≠ (toAdd t'.left.2) * (toAdd y'.right) := by
  intro he
  apply h
  rw [m1Mk_eta p y', m1Mk_eta p t', m1_coords_commute]
  exact he

private noncomputable def m1AutOf (hp : 2 < p) (y' t' : M1 p) (h : ¬ Commute y' t') :
    MulAut (M1 p) := by
  let x' := t' * y' * t'⁻¹ * y'⁻¹
  have hnc : ¬ ∀ a b : M1 p, a * b = b * a := m1_not_comm p
  have hxZ : x' ∈ Subgroup.center (M1 p) :=
    commutator_mem_center p (card_M1 p) t' y'
  have hxy : x' * y' = y' * x' := ((Subgroup.mem_center_iff.mp hxZ) y').symm
  have hxt : t' * x' = x' * t' := (Subgroup.mem_center_iff.mp hxZ) t'
  have hconj : t' * y' * t'⁻¹ = x' * y' := by simp [x', mul_assoc]
  have hyt : y' * t' ≠ t' * y' := h
  let f := m1Lift p (m1_pow_prime p hp x') (m1_pow_prime p hp y') (m1_pow_prime p hp t')
    hxy hxt hconj
  have hfx : f (SemidirectProduct.inl (ofAdd 1, 1)) = x' := by
    dsimp [f, m1Lift]
    rw [SemidirectProduct.lift_inl]
    change cycLift x' _ (ofAdd 1) * cycLift y' _ 1 = x'
    rw [cycLift_gen, map_one, mul_one]
  have hfy : f (SemidirectProduct.inl (1, ofAdd 1)) = y' := by
    dsimp [f, m1Lift]
    rw [SemidirectProduct.lift_inl]
    change cycLift x' _ 1 * cycLift y' _ (ofAdd 1) = y'
    rw [map_one, cycLift_gen, one_mul]
  have hft : f (SemidirectProduct.inr (ofAdd 1)) = t' := by
    dsimp [f, m1Lift]
    simp [cycLift_gen]
  exact (equivOfSurjective f
    (surjective_of_generators3 f ⟨_, hfx⟩ ⟨_, hfy⟩ ⟨_, hft⟩
      (closure_eq_top_of_not_commute p (card_M1 p) hyt))
    rfl (by rw [card_M1]; exact pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)).symm

private theorem m1Lift_y {H : Type*} [Group H] {x y t : H}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (ht : t ^ p = 1) (hxy : x * y = y * x)
    (hxt : t * x = x * t) (hconj : t * y * t⁻¹ = x * y) :
    m1Lift p hx hy ht hxy hxt hconj (m1y p) = y := by
  dsimp [m1Lift, m1y]
  rw [SemidirectProduct.lift_inl]
  change cycLift x hx 1 * cycLift y hy (ofAdd 1) = y
  rw [map_one, cycLift_gen, one_mul]

private theorem m1Lift_t {H : Type*} [Group H] {x y t : H}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (ht : t ^ p = 1) (hxy : x * y = y * x)
    (hxt : t * x = x * t) (hconj : t * y * t⁻¹ = x * y) :
    m1Lift p hx hy ht hxy hxt hconj (m1t p) = t := by
  dsimp [m1Lift, m1t]
  rw [SemidirectProduct.lift_inr, cycLift_gen]

private theorem m1AutOf_y (hp : 2 < p) (y' t' : M1 p) (h : ¬ Commute y' t') :
    m1AutOf p hp y' t' h (m1y p) = y' := by
  dsimp [m1AutOf]
  rw [equivOfSurjective_symm_apply, m1Lift_y]

private theorem m1AutOf_t (hp : 2 < p) (y' t' : M1 p) (h : ¬ Commute y' t') :
    m1AutOf p hp y' t' h (m1t p) = t' := by
  dsimp [m1AutOf]
  rw [equivOfSurjective_symm_apply, m1Lift_t]

private theorem m1AutOf_bijective (hp : 2 < p) :
    Function.Bijective (fun q : { q : M1 p × M1 p // ¬ Commute q.1 q.2 } ↦
      m1AutOf p hp q.val.1 q.val.2 q.property) := by
  constructor
  · intro q r he
    have hy := congrArg (fun e : MulAut (M1 p) ↦ e (m1y p)) he
    have ht := congrArg (fun e : MulAut (M1 p) ↦ e (m1t p)) he
    simp only [m1AutOf_y, m1AutOf_t] at hy ht
    exact Subtype.ext (Prod.ext hy ht)
  · intro φ
    have hφ : ¬ Commute (φ (m1y p)) (φ (m1t p)) := by
      intro hc
      apply m1y_m1t_not_commute p
      rw [commute_iff_eq]
      apply φ.injective
      simpa [map_mul] using hc.eq
    refine ⟨⟨(φ (m1y p), φ (m1t p)), hφ⟩, ?_⟩
    apply MulEquiv.ext
    intro z
    have := hom_eq_of_yt p
      (f := (m1AutOf p hp (φ (m1y p)) (φ (m1t p)) hφ).toMonoidHom)
      (g := φ.toMonoidHom) (m1AutOf_y p hp _ _ hφ) (m1AutOf_t p hp _ _ hφ)
    exact DFunLike.congr_fun this z

private def m1Mat (y' t' : M1 p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![toAdd y'.left.2, toAdd t'.left.2; toAdd y'.right, toAdd t'.right]

private theorem m1Mat_det (y' t' : M1 p) :
    (m1Mat p y' t').det =
      toAdd y'.left.2 * toAdd t'.right - toAdd t'.left.2 * toAdd y'.right := by
  simp [m1Mat, Matrix.det_fin_two_of]

private noncomputable def noncommEquivGL :
    { q : M1 p × M1 p // ¬ Commute q.1 q.2 } ≃
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × ZMod p × ZMod p where
  toFun q :=
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (m1Mat p q.val.1 q.val.2) <| by
      rw [m1Mat_det]
      exact sub_ne_zero.mpr (m1_not_commute_of_coords p q.property),
      toAdd q.val.1.left.1, toAdd q.val.2.left.1)
  invFun q :=
    ⟨(m1Mk p q.2.1 (q.1 0 0) (q.1 1 0), m1Mk p q.2.2 (q.1 0 1) (q.1 1 1)), by
      rw [m1_coords_commute]
      intro he
      apply (Matrix.GeneralLinearGroup.det q.1).ne_zero
      change (q.1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 0
      rw [Matrix.det_fin_two, sub_eq_zero]
      exact he⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact (m1Mk_eta p q.val.1).symm
    · exact (m1Mk_eta p q.val.2).symm
  right_inv q := by
    apply Prod.ext
    · apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [m1Mat]
    · simp

/-- `|Aut(M₁)| = p³(p − 1)(p² − 1)` for odd `p` (Thesis Lemma L5). -/
theorem card_mulAut_M1 (hp : 2 < p) :
    Nat.card (MulAut (M1 p)) = p ^ 3 * (p - 1) * (p ^ 2 - 1) := by
  have hcard :
      Nat.card (MulAut (M1 p)) =
        Nat.card { q : M1 p × M1 p // ¬ Commute q.1 q.2 } :=
    Nat.card_congr (Equiv.ofBijective _ (m1AutOf_bijective p hp)).symm
  rw [hcard, Nat.card_congr (noncommEquivGL p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) =
      (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp [ZMod.card]
  rw [hGL]
  have hp2 : p ^ 2 - p = p * (p - 1) := by
    rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rw [hp2]
  ring

end SkewBraces.OrderP3
