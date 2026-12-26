import SkewBraces.ElementOrders
import SkewBraces.RecognitionM1

/-!
# Two groups of order `p⁴`

`C_p⁴` and `M₁ × C_p` are recognised from their order, their exponent and their commutators.
For `p > 3`, a skew brace with additive group `C_p⁴` has a second group of exponent `p`.
-/

open scoped commutatorElement

namespace SkewBraces.OrderP4

open OrderP3

variable (p : ℕ) [Fact p.Prime]

/-- The elementary abelian group `C_p⁴`. -/
abbrev CpFourth := Cyc p × Cyc p × Cyc p × Cyc p

/-- The group `M₁ × C_p` of order `p⁴`. -/
abbrev M1xCp := M1 p × Cyc p

theorem card_Cyc : Nat.card (Cyc p) = p := by simp [Cyc]

theorem card_CpFourth : Nat.card (CpFourth p) = p ^ 4 := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, card_Cyc]; ring

theorem card_M1xCp : Nat.card (M1xCp p) = p ^ 4 := by
  rw [Nat.card_prod, card_M1, card_Cyc]; ring

theorem cyc_pow_prime (x : Cyc p) : x ^ p = 1 := by
  simpa [card_Cyc] using pow_card_eq_one' (x := x)

variable {p}

private theorem finrank_eq_four {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (hcard : Nat.card V = p ^ 4) : Module.finrank (ZMod p) V = 4 := by
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 4 (Fact.out : p.Prime).ne_zero)
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  rw [hcard, Nat.card_zmod] at h1
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm

private theorem nonempty_addEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] (hV : Nat.card V = p ^ 4) (hW : Nat.card W = p ^ 4) :
    Nonempty (V ≃+ W) := by
  have h0 := pow_ne_zero 4 (Fact.out : p.Prime).ne_zero
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ h0)
  have : Finite W := Nat.finite_of_card_ne_zero (hW ▸ h0)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    ((finrank_eq_four hV).trans (finrank_eq_four hW).symm)
  exact ⟨e.toAddEquiv⟩

/-- An abelian group of order `p⁴` and exponent `p` is `C_p⁴`: it is a vector space over `𝔽_p`. -/
theorem nonempty_mulEquiv_CpFourth {H : Type*} [CommGroup H] (hcard : Nat.card H = p ^ 4)
    (hexp : ∀ a : H, a ^ p = 1) : Nonempty (H ≃* CpFourth p) := by
  let := AddCommGroup.zmodModule (n := p) (G := Additive H) fun x => hexp x.toMul
  let := AddCommGroup.zmodModule (n := p) (G := Additive (CpFourth p)) fun x => by
    change x.toMul ^ p = 1
    ext <;> simp [toAdd_pow]
  obtain ⟨e⟩ := nonempty_addEquiv (p := p) (V := Additive H) (W := Additive (CpFourth p)) hcard
    (card_CpFourth p)
  exact ⟨MulEquiv.toAdditive.symm e⟩

private theorem exists_addHom_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {r : V} (hr : r ≠ 0) : ∃ f : V →+ ZMod p, f r ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hr
  exact ⟨f.toAddMonoidHom, hf⟩

/-- If `H / T` is abelian of exponent `p` and `r ∉ T`, then some homomorphism `H → C_p` is trivial on `T`
and not trivial on `r`. -/
private theorem exists_hom_ne_one {H : Type*} [Group H] (T : Subgroup H) [T.Normal]
    (hexp : ∀ a : H, a ^ p = 1) (hcomm : ∀ a b : H, ⁅a, b⁆ ∈ T) {r : H} (hr : r ∉ T) :
    ∃ χ : H →* Cyc p, (∀ t ∈ T, χ t = 1) ∧ χ r ≠ 1 := by
  let : CommGroup (H ⧸ T) :=
    { (inferInstance : Group (H ⧸ T)) with
      mul_comm := by
        rintro ⟨a⟩ ⟨b⟩
        refine (QuotientGroup.eq (s := T)).mpr ?_
        have h := hcomm b⁻¹ a⁻¹
        rw [commutatorElement_def] at h
        simpa [mul_assoc] using h }
  have hexp' : ∀ x : Additive (H ⧸ T), p • x = 0 := fun x => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
    change x.toMul ^ p = 1
    rw [← ha, ← QuotientGroup.mk_pow, hexp]; rfl
  have hr' : Additive.ofMul (r : H ⧸ T) ≠ 0 := fun h => hr ((QuotientGroup.eq_one_iff r).mp h)
  let := AddCommGroup.zmodModule hexp'
  obtain ⟨f, hf⟩ := exists_addHom_ne_zero (p := p) hr'
  refine ⟨(AddMonoidHom.toMultiplicativeRight f).comp (QuotientGroup.mk' T),
    fun t ht => ?_, fun h => hf h⟩
  have : ((t : H ⧸ T)) = 1 := (QuotientGroup.eq_one_iff t).mpr ht
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, this, map_one]

/-- In a non-abelian group of order `p⁴` and exponent `p`, with all commutators in a central subgroup `T`
of order `p`, there is a central element outside `T`.
Proof: let `u, v` not commute, and let `C` be the kernel of `g ↦ ([g,u], [g,v])`. This map is onto `T × T`, already on the
products `u^i v^j`. So `C` has order `p²` and is abelian, and every element is some `u^i v^j c`. Hence `C` is central. -/
private theorem exists_central_not_mem {H : Type*} [Group H] (hcard : Nat.card H = p ^ 4)
    (hnc : ¬ ∀ a b : H, a * b = b * a) (T : Subgroup H)
    (hT : Nat.card T = p) (hcenter : T ≤ Subgroup.center H) (hcomm : ∀ a b : H, ⁅a, b⁆ ∈ T) :
    ∃ r ∈ Subgroup.center H, r ∉ T := by
  have hpp : p.Prime := Fact.out
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 4 hpp.ne_zero)
  push Not at hnc
  obtain ⟨u, v, huv⟩ := hnc
  have hz : ∀ a b x : H, x * ⁅a, b⁆ = ⁅a, b⁆ * x := fun a b x =>
    Subgroup.mem_center_iff.mp (hcenter (hcomm a b)) x
  -- `g ↦ [g, x]` is a homomorphism to `T`.
  let φ (x : H) : H →* T :=
    { toFun := fun g => ⟨⁅g, x⁆, hcomm g x⟩
      map_one' := Subtype.ext (commutatorElement_one_left x)
      map_mul' := fun g h => Subtype.ext <| by
        change ⁅g * h, x⁆ = ⁅g, x⁆ * ⁅h, x⁆
        rw [show ⁅g * h, x⁆ = g * ⁅h, x⁆ * (x * g⁻¹ * x⁻¹) by
          simp [commutatorElement_def, mul_assoc], hz h x g, mul_assoc,
          ← hz h x (g * (x * g⁻¹ * x⁻¹))]
        simp [commutatorElement_def, mul_assoc] }
  have hφ1 : ∀ x g : H, φ x g = 1 ↔ g * x = x * g := fun x g => by
    rw [← commutatorElement_eq_one_iff_mul_comm]; exact Subtype.ext_iff
  have hφuv : φ v u ≠ 1 := fun h => huv ((hφ1 v u).mp h)
  have hφvu : φ u v ≠ 1 := fun h => huv ((hφ1 u v).mp h).symm
  have hsurj : ∀ s t : T, ∃ i j : ℤ, φ u (u ^ i * v ^ j) = s ∧ φ v (u ^ i * v ^ j) = t := fun s t => by
    obtain ⟨j, hj⟩ := mem_zpowers_of_prime_card hT (g' := s) hφvu
    obtain ⟨i, hi⟩ := mem_zpowers_of_prime_card hT (g' := t) hφuv
    refine ⟨i, j, ?_, ?_⟩
    · rw [map_mul, map_zpow, map_zpow, (hφ1 u u).mpr rfl, one_zpow, one_mul]; exact hj
    · rw [map_mul, map_zpow, map_zpow, (hφ1 v v).mpr rfl, one_zpow, mul_one]; exact hi
  let C := ((φ u).prod (φ v)).ker
  have hC : ∀ g, g ∈ C ↔ g * u = u * g ∧ g * v = v * g := fun g => by
    rw [← hφ1, ← hφ1]; exact Prod.ext_iff
  have hcardC : Nat.card C = p ^ 2 := by
    have h := Subgroup.card_ker_mul_card_of_surjective (f := (φ u).prod (φ v)) fun ⟨s, t⟩ => by
      obtain ⟨i, j, h1, h2⟩ := hsurj s t
      exact ⟨u ^ i * v ^ j, Prod.ext h1 h2⟩
    rw [Nat.card_prod, hT, hcard] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpp.pos hpp.pos) (h.trans (by ring))
  have hCcomm : ∀ c d : C, c * d = d * c :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcardC).is_comm.comm
  obtain ⟨r, hrC, hrT⟩ : ∃ r ∈ C, r ∉ T := by
    by_contra! h
    have := Subgroup.card_le_of_le (H := C) (K := T) h
    rw [hcardC, hT] at this
    nlinarith [hpp.two_le]
  refine ⟨r, Subgroup.mem_center_iff.mpr fun g => ?_, hrT⟩
  obtain ⟨i, j, h1, h2⟩ := hsurj (φ u g) (φ v g)
  have hc : (u ^ i * v ^ j)⁻¹ * g ∈ C := MonoidHom.mem_ker.mpr <| Prod.ext
    (show φ u ((u ^ i * v ^ j)⁻¹ * g) = 1 by rw [map_mul, map_inv, h1, inv_mul_cancel])
    (show φ v ((u ^ i * v ^ j)⁻¹ * g) = 1 by rw [map_mul, map_inv, h2, inv_mul_cancel])
  have hru : Commute r u := ((hC r).mp hrC).1
  have hrv : Commute r v := ((hC r).mp hrC).2
  have h3 : Commute r ((u ^ i * v ^ j)⁻¹ * g) := congrArg Subtype.val (hCcomm ⟨r, hrC⟩ ⟨_, hc⟩)
  have h4 := ((hru.zpow_right i).mul_right (hrv.zpow_right j)).mul_right h3
  rw [mul_inv_cancel_left] at h4
  exact h4.symm

/-- A non-abelian group of order `p⁴` and exponent `p`, with all commutators in a central subgroup of
order `p`, is `M₁ × C_p`. Proof: take a central `r ∉ T` and a normal subgroup `M ⊇ T` of index `p` with `r ∉ M`.
Then the group is `M × ⟨r⟩`, so `M` is not abelian and `M ≅ M₁`. -/
theorem nonempty_mulEquiv_M1xCp {H : Type*} [Group H] (hcard : Nat.card H = p ^ 4)
    (hexp : ∀ a : H, a ^ p = 1) (hnc : ¬ ∀ a b : H, a * b = b * a) (T : Subgroup H)
    (hT : Nat.card T = p) (hcenter : T ≤ Subgroup.center H) (hcomm : ∀ a b : H, ⁅a, b⁆ ∈ T) :
    Nonempty (H ≃* M1xCp p) := by
  have hpp : p.Prime := Fact.out
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 4 hpp.ne_zero)
  have : T.Normal := ⟨fun t ht g => by
    rw [Subgroup.mem_center_iff.mp (hcenter ht) g, mul_inv_cancel_right]; exact ht⟩
  obtain ⟨r, hrc, hrT⟩ := exists_central_not_mem hcard hnc T hT hcenter hcomm
  obtain ⟨χ, -, hχr⟩ := exists_hom_ne_one T hexp hcomm hrT
  have hM : Nat.card χ.ker = p ^ 3 := by
    have hs : Function.Surjective χ := fun y => by
      obtain ⟨k, hk⟩ := mem_zpowers_of_prime_card (card_Cyc p) (g' := y) hχr
      exact ⟨r ^ k, by rw [map_zpow]; exact hk⟩
    have h := Subgroup.card_ker_mul_card_of_surjective hs
    rw [card_Cyc, hcard] at h
    exact Nat.eq_of_mul_eq_mul_right hpp.pos (h.trans (by ring))
  have hr1 : r ≠ 1 := fun h => hrT (h ▸ T.one_mem)
  have hR : Nat.card (Subgroup.zpowers r) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime (hexp r) hr1]
  have hcen : ∀ (m : χ.ker) (c : Subgroup.zpowers r), Commute (m : H) (c : H) := fun m c =>
    Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hrc) c.2) m
  let f : χ.ker × Subgroup.zpowers r →* H :=
    MonoidHom.noncommCoprod χ.ker.subtype (Subgroup.zpowers r).subtype hcen
  have hf : ∀ x, f x = x.1 * x.2 := fun x => rfl
  have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨m, c⟩ h => by
    rw [hf] at h
    have hχc : χ c = 1 := by simpa [MonoidHom.mem_ker.mp m.2] using congrArg χ h
    have hc : c = 1 := by
      by_contra hc
      obtain ⟨k, hk⟩ := mem_zpowers_of_prime_card hR
        (g' := (⟨r, Subgroup.mem_zpowers r⟩ : Subgroup.zpowers r)) hc
      apply hχr
      rw [← show ((c : H) ^ k) = r from congrArg Subtype.val hk, map_zpow, hχc, one_zpow]
    subst hc
    exact Prod.ext (Subtype.ext (by simpa using h)) rfl
  have hbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Nat.card_prod, hM, hR, hcard]; ring⟩
  have hMnc : ¬ ∀ a b : χ.ker, a * b = b * a := fun h => hnc fun a b => by
    obtain ⟨⟨m, c⟩, rfl⟩ := hbij.2 a
    obtain ⟨⟨n, d⟩, rfl⟩ := hbij.2 b
    rw [← map_mul, ← map_mul]
    exact congrArg f (Prod.ext (h m n) (Subtype.ext
      (Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hrc) d.2) c)))
  obtain ⟨e⟩ := nonempty_mulEquiv_M1_of_exponent p hM hMnc fun a => Subtype.ext (hexp a)
  exact ⟨(MulEquiv.ofBijective f hbij).symm.trans
    (e.prodCongr (mulEquivOfPrimeCardEq hR (card_Cyc p)))⟩

/-! ### The exponent of the second group -/

/-- For `p > 3`, a skew brace whose additive group is `C_p⁴` has a second group of exponent `p`, by `orderOf_circElem`. -/
theorem circ_pow_eq_one {N : Type*} [CommGroup N] (hp : 3 < p) (hcard : Nat.card N = p ^ 4)
    (hexp : ∀ a : N, a ^ p = 1) (S : SkewBrace N) (a : CircElem S) : a ^ p = 1 := by
  have hp' : p.Prime := Fact.out
  have h4 : 4 < p := lt_of_le_of_ne hp fun h => by rw [← h] at hp'; norm_num at hp'
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_circElem hp' h4 hcard, orderOf_dvd_iff_pow_eq_one]
  exact hexp a.val

end SkewBraces.OrderP4
