import SkewBraces.AutCp2xCp

set_option linter.style.header false

/-!
# Recognition of groups of order p³

Two-generator presentations for `C_{p²} × C_p` and `M₂` and the automorphism count for `M₂`.
-/

namespace SkewBraces.OrderP3

variable (p : ℕ) [Fact p.Prime]

private instance primeNeZero : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- The homomorphism `C_n → H` that sends the generator to `g`, if `g ^ n = 1`. -/
def cycLift {H : Type*} [Group H] {n : ℕ} [NeZero n] (g : H)
    (hg : g ^ n = 1) : Cyc n →* H where
  toFun a := g ^ (Multiplicative.toAdd a).val
  map_one' := by
    change g ^ (0 : ZMod n).val = 1
    simp
  map_mul' a b := by
    change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
      g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_mod _ _) hg

private theorem cycLift_natCast {H : Type*} [Group H] {n : ℕ} [NeZero n] {g : H}
    (hg : g ^ n = 1) (a : ℕ) :
    cycLift g hg (Multiplicative.ofAdd (a : ZMod n)) = g ^ a := by
  change g ^ (a : ZMod n).val = g ^ a
  rw [ZMod.val_natCast]
  exact pow_eq_pow_of_modEq (Nat.mod_mod _ _) hg

theorem cycLift_gen {H : Type*} [Group H] {n : ℕ} [NeZero n] {g : H}
    (hg : g ^ n = 1) : cycLift g hg (Multiplicative.ofAdd 1) = g := by
  simpa using cycLift_natCast hg 1

private theorem surjective_of_generators {A H : Type*} [Group A] [Group H] (f : A →* H)
    {g h : H} (hg : g ∈ f.range) (hh : h ∈ f.range)
    (hgen : Subgroup.closure {g, h} = ⊤) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hgen, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hg, hh⟩

private noncomputable def equivOfSurjective {A H : Type*} [Group A] [Group H] (f : A →* H)
    (hf : Function.Surjective f) (hcard : Nat.card A = Nat.card H)
    (hpos : Nat.card H ≠ 0) : H ≃* A := by
  letI : Finite A := Nat.finite_of_card_ne_zero (hcard ▸ hpos)
  exact (MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩)).symm

/-- Commuting generators with the two cyclic power relations recognise `C_{p²} × C_p` (Step 10). -/
theorem nonempty_mulEquiv_Cp2xCp {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) {g h : H}
    (hg : g ^ p ^ 2 = 1) (hh : h ^ p = 1) (hcomm : h * g = g * h)
    (hgen : Subgroup.closure {g, h} = ⊤) : Nonempty (H ≃* Cp2xCp p) := by
  let f : Cp2xCp p →* H :=
    (cycLift g hg).noncommCoprod (cycLift h hh) fun a b ↦
      (show Commute g h from hcomm.symm).pow_pow _ _
  refine ⟨equivOfSurjective f (surjective_of_generators f ?_ ?_ hgen)
    ((card_Cp2xCp p).trans hcard.symm)
    (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)⟩
  · refine ⟨(Multiplicative.ofAdd 1, 1), ?_⟩
    change cycLift g hg (Multiplicative.ofAdd 1) * cycLift h hh 1 = g
    rw [cycLift_gen, map_one, mul_one]
  · refine ⟨(1, Multiplicative.ofAdd 1), ?_⟩
    change cycLift g hg 1 * cycLift h hh (Multiplicative.ofAdd 1) = h
    rw [map_one, cycLift_gen, one_mul]

private theorem conj_pow_gen {H : Type*} [Group H] {g h : H} {a : ℕ}
    (hc : MulAut.conj h g = g ^ a) (m : ℕ) :
    MulAut.conj (h ^ m) g = g ^ (a ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' h, map_mul, MulAut.mul_apply, ih, map_pow, hc, ← pow_mul, pow_succ' a]

omit [Fact p.Prime] in
private theorem linear_pow (k m : ℕ) :
    (((1 + k * p) ^ m : ℕ) : ZMod (p ^ 2)) = 1 + (m : ZMod (p ^ 2)) * k * p := by
  have hp2 : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast [pow_succ] at ih ⊢
    rw [ih]
    calc
      (1 + (m : ZMod (p ^ 2)) * k * p) * (1 + k * p) =
          1 + (m + 1 : ZMod (p ^ 2)) * k * p +
            (m : ZMod (p ^ 2)) * k * k * ((p : ZMod (p ^ 2)) * p) := by ring
      _ = _ := by rw [hp2, mul_zero, add_zero]

private def m2Lift {H : Type*} [Group H] {g h : H}
    (hg : g ^ p ^ 2 = 1) (hh : h ^ p = 1)
    (hc : h * g * h⁻¹ = g ^ (1 + p)) : M2 p →* H :=
  SemidirectProduct.lift (cycLift g hg) (cycLift h hh) <| by
    intro b
    apply MonoidHom.ext
    intro a
    change cycLift g hg (((powOnePlusP p) ^ (Multiplicative.toAdd b).val) a) =
      MulAut.conj (h ^ (Multiplicative.toAdd b).val) (g ^ (Multiplicative.toAdd a).val)
    rw [powOnePlusP_pow, map_pow, conj_pow_gen hc, ← pow_mul]
    refine (congrArg (fun x : ZMod (p ^ 2) ↦ cycLift g hg (Multiplicative.ofAdd x)) ?_).trans
      (cycLift_natCast hg _)
    have hl := linear_pow p 1 (Multiplicative.toAdd b).val
    simp only [Nat.one_mul, Nat.cast_one, mul_one] at hl
    rw [Nat.cast_mul, hl, ZMod.natCast_zmod_val]

/-- The two cyclic power relations and the presentation relation recognise `M₂` (Step 10). -/
theorem nonempty_mulEquiv_M2 {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3) {g h : H}
    (hg : g ^ p ^ 2 = 1) (hh : h ^ p = 1) (hconj : h * g * h⁻¹ = g ^ (1 + p))
    (hgen : Subgroup.closure {g, h} = ⊤) : Nonempty (H ≃* M2 p) := by
  let f := m2Lift p hg hh hconj
  refine ⟨equivOfSurjective f (surjective_of_generators f ?_ ?_ hgen)
    ((card_M2 p).trans hcard.symm)
    (hcard ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)⟩
  · exact ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), by simp [f, m2Lift, cycLift_gen]⟩
  · exact ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), by simp [f, m2Lift, cycLift_gen]⟩

/-- A conjugation exponent `1 + k * p` with `p ∤ k` also recognises `M₂` (Step 10). -/
theorem nonempty_mulEquiv_M2_of_not_dvd {H : Type*} [Group H] (hcard : Nat.card H = p ^ 3)
    {g h : H} {k : ℕ} (hk : ¬ p ∣ k) (hg : g ^ p ^ 2 = 1) (hh : h ^ p = 1)
    (hconj : h * g * h⁻¹ = g ^ (1 + k * p))
    (hgen : Subgroup.closure {g, h} = ⊤) : Nonempty (H ≃* M2 p) := by
  have hk0 : (k : ZMod p) ≠ 0 := fun he ↦ hk ((ZMod.natCast_eq_zero_iff k p).mp he)
  let m := ((k : ZMod p)⁻¹).val
  have hm : m * k ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simp [m, hk0])
  have hm' : m * k * p ≡ p [MOD p ^ 2] := by
    simpa [sq, mul_comm] using hm.mul_right' p
  have he : ((1 + k * p) ^ m : ℕ) ≡ 1 + p [MOD p ^ 2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [linear_pow, Nat.cast_add, Nat.cast_one, ← Nat.cast_mul, ← Nat.cast_mul,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm']
  refine nonempty_mulEquiv_M2 p hcard (h := h ^ m) hg
    (by rw [pow_right_comm, hh, one_pow]) ?_ ?_
  · change MulAut.conj (h ^ m) g = _
    exact (conj_pow_gen hconj m).trans (pow_eq_pow_of_modEq he hg)
  · apply top_unique
    rw [← hgen, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Subgroup.subset_closure (by simp), ?_⟩
    have hpw : h ^ (m * k) = h := by simpa using pow_eq_pow_of_modEq hm hh
    have hmem := Subgroup.pow_mem (Subgroup.closure {g, h ^ m})
      (Subgroup.subset_closure (by simp : h ^ m ∈ ({g, h ^ m} : Set H))) k
    change h ∈ Subgroup.closure {g, h ^ m}
    simpa only [← pow_mul, hpw] using hmem

/-- The abelian direct product and the nonabelian semidirect product are distinct (Step 10). -/
theorem isEmpty_mulEquiv_Cp2xCp_M2 : IsEmpty (Cp2xCp p ≃* M2 p) := by
  refine ⟨fun e ↦ m2_not_comm p fun a b ↦ ?_⟩
  have hc := congrArg e (mul_comm (e.symm a) (e.symm b))
  simpa only [map_mul, MulEquiv.apply_symm_apply] using hc

private abbrev m2Pair (a : ZMod (p ^ 2)) (b : ZMod p) : M2 p :=
  ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd b⟩

private abbrev sigma : M2 p := m2Pair p 1 0
private abbrev tau : M2 p := m2Pair p 0 1

private theorem m2Pair_mul (a c : ZMod (p ^ 2)) (b d : ZMod p) :
    m2Pair p a b * m2Pair p c d =
      m2Pair p (a + (1 + (b.val : ZMod (p ^ 2)) * p) * c) (b + d) := by
  apply SemidirectProduct.ext
  · exact congrArg (fun x : Cyc (p ^ 2) ↦ Multiplicative.ofAdd (a + Multiplicative.toAdd x))
      (powOnePlusP_pow p b.val (Multiplicative.ofAdd c))
  · rfl

private theorem m2Pair_left_inj {a c : ZMod (p ^ 2)} {b d : ZMod p}
    (h : m2Pair p a b = m2Pair p c d) : a = c :=
  congrArg (fun x : M2 p ↦ Multiplicative.toAdd x.left) h

private theorem m2Pair_pow (a : ZMod (p ^ 2)) (b : ZMod p) (n : ℕ) :
    m2Pair p a b ^ n =
      m2Pair p (((n : ZMod (p ^ 2)) + ((n.choose 2 : ℕ) : ZMod (p ^ 2)) * b.val * p) * a)
        ((n : ZMod p) * b) := by
  -- The action is linear in the right coordinate since p² vanishes on the left.
  have hp2 : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, m2Pair_mul, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    congr 1
    · push_cast
      calc
        _ = ((n + 1 : ZMod (p ^ 2)) + (n + n.choose 2) * b.val * p) * a +
            (n.choose 2 : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) ^ 2 * a *
              ((p : ZMod (p ^ 2)) * p) := by ring
        _ = _ := by rw [hp2, mul_zero, add_zero]
    · push_cast
      ring

private theorem m2Pair_pow_prime (hp : 2 < p) (a : ZMod (p ^ 2)) (b : ZMod p) :
    m2Pair p a b ^ p = m2Pair p ((p : ZMod (p ^ 2)) * a) 0 := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
  have hz : ((p.choose 2 : ℕ) : ZMod (p ^ 2)) * b.val * p = 0 := by
    rw [hk, Nat.cast_mul]
    calc
      _ = (k : ZMod (p ^ 2)) * b.val * ((p : ZMod (p ^ 2)) ^ 2) := by ring
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero]
  rw [m2Pair_pow, hz, add_zero, ZMod.natCast_self, zero_mul]

private theorem m2_normal (a : ZMod (p ^ 2)) (b : ZMod p) :
    m2Pair p a b = sigma p ^ a.val * tau p ^ b.val := by
  rw [m2Pair_pow, m2Pair_pow, m2Pair_mul]
  simp

private theorem m2_pow_prime_eq_one (hp : 2 < p) (a : ZMod (p ^ 2)) (b : ZMod p) :
    m2Pair p a b ^ p = 1 ↔ redP p a = 0 := by
  rw [m2Pair_pow_prime p hp, ← p_mul_eq_zero_iff]
  change m2Pair p ((p : ZMod (p ^ 2)) * a) 0 = m2Pair p 0 0 ↔ _
  exact ⟨m2Pair_left_inj p, fun h ↦ by rw [h]⟩

private theorem m2_pow_sq (hp : 2 < p) (a : ZMod (p ^ 2)) (b : ZMod p) :
    m2Pair p a b ^ p ^ 2 = 1 := by
  have he : m2Pair p a b ^ p ^ 2 = (m2Pair p a b ^ p) ^ p := by
    simpa only [sq] using (pow_mul (m2Pair p a b) p p)
  rw [he, m2Pair_pow_prime p hp, m2Pair_pow_prime p hp, ← mul_assoc,
    ← Nat.cast_mul, ← sq, ZMod.natCast_self, zero_mul]
  rfl

private theorem m2_conj_iff (hp : 2 < p) {a c : ZMod (p ^ 2)} {b d : ZMod p}
    (ha : IsUnit a) (hc : redP p c = 0) :
    m2Pair p c d * m2Pair p a b * (m2Pair p c d)⁻¹ = m2Pair p a b ^ (1 + p) ↔ d = 1 := by
  have hc' := (p_mul_eq_zero_iff p c).mpr hc
  rw [mul_inv_eq_iff_eq_mul, Nat.add_comm 1 p, pow_succ (m2Pair p a b) p, m2Pair_pow_prime p hp,
    m2Pair_mul, m2Pair_mul, m2Pair_mul]
  simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, zero_add]
  have hbc : (1 + (b.val : ZMod (p ^ 2)) * p) * c = c := by
    rw [add_mul, one_mul, mul_assoc, hc', mul_zero, add_zero]
  rw [hbc]
  constructor
  · intro h
    have hl := m2Pair_left_inj p h
    have hcancel : a * ((p : ZMod (p ^ 2)) * ((d.val : ZMod (p ^ 2)) - 1)) = a * 0 := by
      linear_combination hl
    have hz := (p_mul_eq_zero_iff p _).mp (ha.mul_right_inj.mp hcancel)
    simpa only [map_sub, map_one, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hz
  · rintro rfl
    rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one]
    congr 1
    · push_cast
      ring
    · exact add_comm _ _

private def m2CoordsFun (x : M2 p) : Multiplicative (ZMod p × ZMod p) :=
  Multiplicative.ofAdd (redP p (Multiplicative.toAdd x.left), Multiplicative.toAdd x.right)

private def m2Coords : M2 p →* Multiplicative (ZMod p × ZMod p) where
  toFun := m2CoordsFun p
  map_one' := by simp [m2CoordsFun]
  map_mul' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    change m2CoordsFun p (m2Pair p (Multiplicative.toAdd a) (Multiplicative.toAdd b) *
      m2Pair p (Multiplicative.toAdd c) (Multiplicative.toAdd d)) = _
    rw [m2Pair_mul]
    apply congrArg Multiplicative.ofAdd
    apply Prod.ext
    · change redP p (_ + (1 + _ * _) * _) = redP p _ + redP p _
      simp
    · rfl

private theorem orderOf_sigma : orderOf (sigma p) = p ^ 2 := by
  change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd 1) : M2 p) = _
  rw [orderOf_injective _ SemidirectProduct.inl_injective, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]

private theorem m2_surjective (f : M2 p →* M2 p) {a c : ZMod (p ^ 2)} {b : ZMod p}
    (hs : f (sigma p) = m2Pair p a b) (ht : f (tau p) = m2Pair p c 1)
    (ha : IsUnit a) (hc : redP p c = 0) : Function.Surjective f := by
  have hu : m2Pair p a b ∈ f.range := ⟨sigma p, hs⟩
  have hv : m2Pair p c 1 ∈ f.range := ⟨tau p, ht⟩
  -- Cancel the right coordinate using the second image, then recover σ from a unit power.
  let w := m2Pair p a b * (m2Pair p c 1 ^ b.val)⁻¹
  have hw : w ∈ f.range := f.range.mul_mem hu (f.range.inv_mem (f.range.pow_mem hv _))
  let x := Multiplicative.toAdd w.left
  let y := Multiplicative.toAdd w.right
  have hcoords : m2Coords p w = Multiplicative.ofAdd (redP p a, 0) := by
    rw [show w = m2Pair p a b * (m2Pair p c 1 ^ b.val)⁻¹ from rfl, map_mul, map_inv, map_pow]
    change Multiplicative.ofAdd (redP p a, b) *
      (Multiplicative.ofAdd (redP p c, (1 : ZMod p)) ^ b.val)⁻¹ = _
    rw [hc, ← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add]
    congr 1
    apply Prod.ext <;> simp [nsmul_eq_mul]
  have hx : redP p x = redP p a :=
    congrArg (fun v : Multiplicative (ZMod p × ZMod p) ↦ (Multiplicative.toAdd v).1) hcoords
  have hy : y = 0 :=
    congrArg (fun v : Multiplicative (ZMod p × ZMod p) ↦ (Multiplicative.toAdd v).2) hcoords
  have hunit : IsUnit x := by rwa [isUnit_iff_redP_ne_zero, hx, ← isUnit_iff_redP_ne_zero]
  have hwgen : w = sigma p ^ x.val := by
    change m2Pair p x y = _
    rw [hy, m2_normal, ZMod.val_zero, pow_zero, mul_one]
  have hsgen : sigma p ∈ Subgroup.zpowers w := by
    rw [hwgen, mem_zpowers_pow_iff, orderOf_sigma, ← Nat.Coprime,
      ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hunit
  have hs' := Subgroup.zpowers_le.mpr hw hsgen
  have ht' : tau p ∈ f.range := by
    rw [m2_normal, ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one] at hv
    simpa only [inv_mul_cancel_left] using
      f.range.mul_mem (f.range.inv_mem (f.range.pow_mem hs' c.val)) hv
  intro ⟨s, t⟩
  change m2Pair p (Multiplicative.toAdd s) (Multiplicative.toAdd t) ∈ f.range
  rw [m2_normal]
  exact f.range.mul_mem (f.range.pow_mem hs' _) (f.range.pow_mem ht' _)

private abbrev M2AutParam :=
  (ZMod (p ^ 2))ˣ × ZMod p × (redP p).toAddMonoidHom.ker

private noncomputable def m2AutOf (hp : 2 < p) (q : M2AutParam p) : MulAut (M2 p) := by
  obtain ⟨a, b, c⟩ := q
  let f := m2Lift p (m2_pow_sq p hp (a : ZMod (p ^ 2)) b)
    ((m2_pow_prime_eq_one p hp c 1).mpr c.property)
    ((m2_conj_iff p hp a.isUnit c.property).mpr rfl)
  have hs : f (sigma p) = m2Pair p a b := by
    change f (SemidirectProduct.inl (Multiplicative.ofAdd 1)) = _
    simp [f, m2Lift, cycLift_gen]
  have ht : f (tau p) = m2Pair p c 1 := by
    change f (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = _
    simp [f, m2Lift, cycLift_gen]
  exact (equivOfSurjective f (m2_surjective p f hs ht a.isUnit c.property) rfl
    (by rw [card_M2]; exact pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)).symm

private theorem m2AutOf_sigma (hp : 2 < p) (q : M2AutParam p) :
    m2AutOf p hp q (sigma p) = m2Pair p q.1 q.2.1 := by
  rcases q with ⟨a, b, c⟩
  change m2AutOf p hp (a, b, c) (SemidirectProduct.inl (Multiplicative.ofAdd 1)) = _
  simp [m2AutOf, equivOfSurjective, m2Lift, cycLift_gen]

private theorem m2AutOf_tau (hp : 2 < p) (q : M2AutParam p) :
    m2AutOf p hp q (tau p) = m2Pair p q.2.2 1 := by
  rcases q with ⟨a, b, c⟩
  change m2AutOf p hp (a, b, c) (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = _
  simp [m2AutOf, equivOfSurjective, m2Lift, cycLift_gen]

private theorem m2AutOf_bijective (hp : 2 < p) : Function.Bijective (m2AutOf p hp) := by
  constructor
  · intro q r he
    have hs := congrArg (fun e : MulAut (M2 p) ↦ e (sigma p)) he
    have ht := congrArg (fun e : MulAut (M2 p) ↦ e (tau p)) he
    simp only [m2AutOf_sigma] at hs
    simp only [m2AutOf_tau] at ht
    exact Prod.ext (Units.ext (m2Pair_left_inj p hs))
      (Prod.ext (congrArg (fun x : M2 p ↦ Multiplicative.toAdd x.right) hs)
        (Subtype.ext (m2Pair_left_inj p ht)))
  · intro e
    let a := Multiplicative.toAdd (e (sigma p)).left
    let b := Multiplicative.toAdd (e (sigma p)).right
    let c := Multiplicative.toAdd (e (tau p)).left
    let d := Multiplicative.toAdd (e (tau p)).right
    have hs : e (sigma p) = m2Pair p a b := rfl
    have ht : e (tau p) = m2Pair p c d := rfl
    have ha : IsUnit a := by
      apply (isUnit_iff_redP_ne_zero p a).mpr
      intro hz
      have hpow : e (sigma p ^ p) = e 1 := by
        rw [map_pow, hs, map_one]
        exact (m2_pow_prime_eq_one p hp a b).mpr hz
      have hbad := (m2_pow_prime_eq_one p hp 1 0).mp (e.injective hpow)
      simp at hbad
    have hc : redP p c = 0 := by
      apply (m2_pow_prime_eq_one p hp c d).mp
      have hpow : tau p ^ p = 1 := (m2_pow_prime_eq_one p hp 0 1).mpr (map_zero _)
      rw [← ht, ← map_pow, hpow, map_one]
    have hd : d = 1 := by
      apply (m2_conj_iff p hp (b := b) (d := d) ha hc).mp
      have hrel : tau p * sigma p * (tau p)⁻¹ = sigma p ^ (1 + p) := m2_conj_gen p
      simpa only [map_mul, map_inv, map_pow, hs, ht] using congrArg e hrel
    let q : M2AutParam p := (ha.unit, b, ⟨c, hc⟩)
    refine ⟨q, MulEquiv.ext fun x ↦ ?_⟩
    rcases x with ⟨s, t⟩
    change m2AutOf p hp q (m2Pair p (Multiplicative.toAdd s) (Multiplicative.toAdd t)) =
      e (m2Pair p (Multiplicative.toAdd s) (Multiplicative.toAdd t))
    rw [m2_normal, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      m2AutOf_sigma, m2AutOf_tau, hs, ht, hd]
    simp [q]

/-- The automorphism group of `M₂` has order `p³(p − 1)` for odd `p` (Thesis Lemma L4). -/
theorem card_mulAut_M2 (hp : 2 < p) : Nat.card (MulAut (M2 p)) = p ^ 3 * (p - 1) := by
  have hred : Function.Surjective (redP p).toAddMonoidHom :=
    ZMod.castHom_surjective (dvd_pow_self p (by decide))
  have hker := AddSubgroup.card_ker_mul_card_of_surjective hred
  have hker' : Nat.card (redP p).toAddMonoidHom.ker = p := by
    simp only [Nat.card_zmod, sq] at hker
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos hker
  have hunit : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    simpa using Nat.totient_prime_pow_succ (Fact.out : p.Prime) 1
  rw [Nat.card_congr (Equiv.ofBijective _ (m2AutOf_bijective p hp)).symm]
  change Nat.card ((ZMod (p ^ 2))ˣ × ZMod p × (redP p).toAddMonoidHom.ker) = _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, hunit, hker']
  ring

end SkewBraces.OrderP3
