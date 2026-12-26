import SkewBraces.PowersCp2xCp
import SkewBraces.FamilyCp2xCp

set_option linter.style.header false

/-!
# Completeness of the five-parameter family for `C_{p²} × C_p`

Steps 4–6 of the order-`p³` plan: every regular subgroup of `Hol(C_{p²} × C_p)`
for `p > 3` is uniquely of the form `cp2xCpSubgroup`.
-/

namespace SkewBraces.OrderP3

open Multiplicative

variable (p : ℕ) [Fact p.Prime]

private instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Class of the left component in `V = N/Z`. -/
private def cl (w : Hol (Cp2xCp p)) : ZMod p × ZMod p :=
  (redP p (toAdd w.left.1), toAdd w.left.2)

/-- Middle Sylow entry, read off from the image of `e₁`. -/
private def mid (α : MulAut (Cp2xCp p)) : ZMod p :=
  toAdd (α ((ofAdd 1, 1) : Cp2xCp p)).2

private theorem mid_sylAut (A B C : ZMod p) : mid p (sylAut p A B C) = B := by
  change toAdd ((sylAut p A B C) (ofAdd 1, ofAdd 0)).2 = B
  rw [sylAut_apply]
  simp

private theorem mid_mul {α β : MulAut (Cp2xCp p)}
    (hα : ∃ A B C, α = sylAut p A B C) (hβ : ∃ A B C, β = sylAut p A B C) :
    mid p (α * β) = mid p α + mid p β := by
  obtain ⟨A, B, C, rfl⟩ := hα
  obtain ⟨A', B', C', rfl⟩ := hβ
  rw [sylAut_mul, mid_sylAut, mid_sylAut, mid_sylAut]

private theorem cl_mul {u w : Hol (Cp2xCp p)} {A B C : ZMod p}
    (hu : u.right = sylAut p A B C) :
    cl p (u * w) =
      ((cl p u).1 + (cl p w).1, (cl p u).2 + (cl p w).2 + B * (cl p w).1) := by
  have hw : w.left = (ofAdd (toAdd w.left.1), ofAdd (toAdd w.left.2)) :=
    Prod.ext (ofAdd_toAdd _).symm (ofAdd_toAdd _).symm
  have hleft : (u * w).left =
      u.left * (ofAdd (toAdd w.left.1 + mulP p (A * redP p (toAdd w.left.1) + C * toAdd w.left.2)),
        ofAdd (toAdd w.left.2 + B * redP p (toAdd w.left.1))) := by
    change u.left * u.right w.left = _
    rw [hu, hw, sylAut_apply, toAdd_ofAdd, toAdd_ofAdd]
  apply Prod.ext
  · change redP p (toAdd (u * w).left.1) =
      redP p (toAdd u.left.1) + redP p (toAdd w.left.1)
    rw [hleft, Prod.fst_mul, toAdd_mul, toAdd_ofAdd, map_add, map_add, redP_mulP, add_zero]
  · change toAdd (u * w).left.2 =
      toAdd u.left.2 + toAdd w.left.2 + B * redP p (toAdd w.left.1)
    rw [hleft, Prod.snd_mul, toAdd_mul, toAdd_ofAdd, add_assoc]

private theorem right_eq_of_cl_eq (hp : 3 < p) {H : Subgroup (Hol (Cp2xCp p))}
    (hreg : IsRegular H) {u v : Hol (Cp2xCp p)} (hu : u ∈ H) (hv : v ∈ H)
    (hcl : cl p u = cl p v) : u.right = v.right := by
  have h1 : redP p (toAdd u.left.1) = redP p (toAdd v.left.1) :=
    congrArg (fun z : ZMod p × ZMod p => z.1) hcl
  have h2 : u.left.2 = v.left.2 :=
    toAdd.injective (congrArg (fun z : ZMod p × ZMod p => z.2) hcl)
  exact right_eq_of_redP_eq p hp hreg hu hv h1 h2

private theorem fst_cl_pow {H : Subgroup (Hol (Cp2xCp p))} (hreg : IsRegular H)
    {g : Hol (Cp2xCp p)} (hg : g ∈ H) (hg1 : (cl p g).1 = 1) (k : ℕ) :
    (cl p (g ^ k)).1 = k := by
  induction k with
  | zero =>
    simp [cl]
  | succ k ih =>
    obtain ⟨A, B, C, hABC⟩ := exists_right_eq_sylAut p hreg (H.pow_mem hg k)
    rw [show g ^ (k + 1) = g ^ k * g from pow_succ _ _, cl_mul p hABC, ih, hg1,
      Nat.cast_succ]

private theorem cl_pow_e2 {H : Subgroup (Hol (Cp2xCp p))} (hreg : IsRegular H)
    {h : Hol (Cp2xCp p)} (hh : h ∈ H) (hcl : cl p h = (0, 1)) (k : ℕ) :
    cl p (h ^ k) = (0, (k : ZMod p)) := by
  induction k with
  | zero =>
    simp [cl]
  | succ k ih =>
    obtain ⟨A, B, C, hABC⟩ := exists_right_eq_sylAut p hreg (H.pow_mem hh k)
    rw [show h ^ (k + 1) = h ^ k * h from pow_succ _ _, cl_mul p hABC, ih, hcl]
    simp [Nat.cast_succ]

private theorem mid_pow_e2 {H : Subgroup (Hol (Cp2xCp p))} (hreg : IsRegular H)
    {h : Hol (Cp2xCp p)} (hh : h ∈ H) {β : ZMod p} (hmid : mid p h.right = β) (k : ℕ) :
    mid p (h ^ k).right = k * β := by
  induction k with
  | zero =>
    simp [mid]
  | succ k ih =>
    have hk : ∃ A B C, (h ^ k).right = sylAut p A B C :=
      exists_right_eq_sylAut p hreg (H.pow_mem hh k)
    have hh' : ∃ A B C, h.right = sylAut p A B C := exists_right_eq_sylAut p hreg hh
    rw [show h ^ (k + 1) = h ^ k * h from pow_succ _ _, SemidirectProduct.mul_right,
      mid_mul p hk hh', ih, hmid, Nat.cast_succ, add_mul, one_mul]

/-- Steps 4–6: every regular subgroup of `Hol(C_{p²} × C_p)` lies in the five-parameter family. -/
theorem exists_cp2xCpParam_of_isRegular (hp : 3 < p) {H : Subgroup (Hol (Cp2xCp p))}
    (hreg : IsRegular H) :
    ∃ q : Cp2xCpParam p, H = cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q := by
  obtain ⟨gH, hgact, -⟩ := hreg (1 : Cp2xCp p) (ofAdd 1, 1)
  obtain ⟨hH, hhact, -⟩ := hreg (1 : Cp2xCp p) (1, ofAdd 1)
  let g : Hol (Cp2xCp p) := gH
  let h : Hol (Cp2xCp p) := hH
  have hg : g ∈ H := gH.property
  have hh : h ∈ H := hH.property
  have hgleft : g.left = (ofAdd 1, 1) := by simpa [g, holAct] using hgact
  have hhleft : h.left = (1, ofAdd 1) := by simpa [h, holAct] using hhact
  have hclg : cl p g = (1, 0) := by simp [cl, hgleft]
  have hclh : cl p h = (0, 1) := by simp [cl, hhleft]
  obtain ⟨a, b, c, hgABC⟩ := exists_right_eq_sylAut p hreg hg
  obtain ⟨s, β, t, hhABC⟩ := exists_right_eq_sylAut p hreg hh
  have hmidg : mid p g.right = b := by rw [hgABC, mid_sylAut]
  have hmidh : mid p h.right = β := by rw [hhABC, mid_sylAut]
  have hβ : β = 0 := by
    let k : ℕ := (1 + β).val
    have hk : (k : ZMod p) = 1 + β := ZMod.natCast_zmod_val _
    have hpowcl : cl p (h ^ k) = (0, 1 + β) := by rw [cl_pow_e2 p hreg hh hclh, hk]
    have hpowmid : mid p (h ^ k).right = (1 + β) * β := by
      rw [mid_pow_e2 p hreg hh hmidh, hk]
    have hcl_hg : cl p (h * g) = (1, 1 + β) := by
      rw [cl_mul p hhABC, hclh, hclg]
      simp
    have hcl_ghk : cl p (g * h ^ k) = (1, 1 + β) := by
      rw [cl_mul p hgABC, hclg, hpowcl]
      simp
    have hright : (h * g).right = (g * h ^ k).right :=
      right_eq_of_cl_eq p hp hreg (H.mul_mem hh hg) (H.mul_mem hg (H.pow_mem hh k))
        (hcl_hg.trans hcl_ghk.symm)
    have hmid_eq : mid p (h * g).right = mid p (g * h ^ k).right := congrArg (mid p) hright
    have hg' : ∃ A B C, g.right = sylAut p A B C := ⟨a, b, c, hgABC⟩
    have hh' : ∃ A B C, h.right = sylAut p A B C := ⟨s, β, t, hhABC⟩
    have hhk : ∃ A B C, (h ^ k).right = sylAut p A B C :=
      exists_right_eq_sylAut p hreg (H.pow_mem hh k)
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, mid_mul p hh' hg',
      mid_mul p hg' hhk, hmidh, hmidg, hpowmid] at hmid_eq
    have hβeq : β = (1 + β) * β :=
      add_right_cancel (hmid_eq.trans (add_comm _ _))
    rw [add_mul, one_mul] at hβeq
    have hsq : β * β = 0 :=
      (add_left_cancel (a := β) (by rw [add_zero, ← hβeq])).symm
    exact mul_self_eq_zero.mp hsq
  have hhABC0 : h.right = sylAut p s 0 t := by rw [hhABC, hβ]
  have hbt : b * t = 0 := by
    have hcl_gh : cl p (g * h) = (1, 1) := by
      rw [cl_mul p hgABC, hclg, hclh]
      simp
    have hcl_hg : cl p (h * g) = (1, 1) := by
      rw [cl_mul p hhABC0, hclh, hclg]
      simp
    have hright : (g * h).right = (h * g).right :=
      right_eq_of_cl_eq p hp hreg (H.mul_mem hg hh) (H.mul_mem hh hg)
        (hcl_gh.trans hcl_hg.symm)
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, hgABC, hhABC0, sylAut_mul,
      sylAut_mul] at hright
    have hinj :=
      @sylAut_injective p _ (a + s + c * 0, b + 0, c + t) (s + a + t * b, 0 + b, t + c) hright
    have hfirst : a + s = a + s + t * b := by
      simpa [mul_zero, add_zero, add_comm s a] using congrArg Prod.fst hinj
    have : t * b = 0 :=
      add_left_cancel (a := a + s) (by rw [add_zero, ← hfirst])
    rwa [mul_comm]
  let q : Cp2xCpParam p := ⟨(a, b, c, s, t), hbt⟩
  let hp2 : 2 < p := Nat.lt_of_succ_lt hp
  let K := cp2xCpSubgroup p hp2 q
  have hgK : g ∈ K := by
    rw [mem_cp2xCpSubgroup, hgleft, hgABC]
    simpa [q] using (cp2xCpLam_e1 p q).symm
  have hhK : h ∈ K := by
    rw [mem_cp2xCpSubgroup, hhleft, hhABC0]
    simpa [q] using (cp2xCpLam_e2 p q).symm
  have hle : H ≤ K := by
    intro w hw
    let x := (cl p w).1
    let y := (cl p w).2
    have hgx : (cl p (g ^ x.val)).1 = x := by
      rw [fst_cl_pow p hreg hg (by simp [hclg]), ZMod.natCast_zmod_val]
    let y0 := (cl p (g ^ x.val)).2
    let m : ℕ := (y - y0).val
    have hm : (m : ZMod p) = y - y0 := ZMod.natCast_zmod_val _
    have hpowh : cl p (h ^ m) = (0, y - y0) := by rw [cl_pow_e2 p hreg hh hclh, hm]
    obtain ⟨A, B, C, hABC⟩ := exists_right_eq_sylAut p hreg (H.pow_mem hg x.val)
    have hclk : cl p (g ^ x.val * h ^ m) = (x, y) := by
      rw [cl_mul p hABC, hpowh]
      refine Prod.ext ?_ ?_
      · simp [hgx]
      · change (cl p (g ^ x.val)).2 + (y - y0) + B * 0 = y
        rw [mul_zero, add_zero, show (cl p (g ^ x.val)).2 = y0 from rfl, add_comm,
          sub_add_cancel]
    have hkH : g ^ x.val * h ^ m ∈ H := H.mul_mem (H.pow_mem hg _) (H.pow_mem hh _)
    have hkK : g ^ x.val * h ^ m ∈ K := K.mul_mem (K.pow_mem hgK _) (K.pow_mem hhK _)
    have hright : w.right = (g ^ x.val * h ^ m).right :=
      right_eq_of_cl_eq p hp hreg hw hkH (by simp [x, y, hclk])
    have hclw : cl p w = cl p (g ^ x.val * h ^ m) := by simp [x, y, hclk]
    rw [mem_cp2xCpSubgroup] at hkK ⊢
    change w.right = cp2xCpLam p q (cl p w).1 (cl p w).2
    change (g ^ x.val * h ^ m).right =
      cp2xCpLam p q (cl p (g ^ x.val * h ^ m)).1 (cl p (g ^ x.val * h ^ m)).2 at hkK
    rw [hright, hclw]
    exact hkK
  refine ⟨q, Subgroup.eq_of_le_of_card_ge hle (le_of_eq ?_)⟩
  rw [card_eq_of_isRegular (cp2xCpSubgroup_isRegular p hp2 q), card_eq_of_isRegular hreg]

/-- The five-parameter family enumerates the regular subgroups exactly once. -/
theorem cp2xCpSubgroup_bijective (hp : 3 < p) :
    Function.Bijective (fun q : Cp2xCpParam p =>
      (⟨cp2xCpSubgroup p (Nat.lt_of_succ_lt hp) q,
        cp2xCpSubgroup_isRegular p (Nat.lt_of_succ_lt hp) q⟩ :
        {H : Subgroup (Hol (Cp2xCp p)) // IsRegular H})) := by
  constructor
  · intro q q' hq
    exact cp2xCpSubgroup_injective p (Nat.lt_of_succ_lt hp) (congrArg Subtype.val hq)
  · intro H
    obtain ⟨q, hq⟩ := exists_cp2xCpParam_of_isRegular p hp H.property
    exact ⟨q, Subtype.ext hq.symm⟩

end SkewBraces.OrderP3
