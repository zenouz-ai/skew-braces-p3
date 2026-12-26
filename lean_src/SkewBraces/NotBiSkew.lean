import SkewBraces.TheoremB

set_option linter.style.header false

/-!
# A skew brace that is not bi-skew, and its dual (Example `ex:notbiskew`)

The points of `C_p³` are written `(z; x, y)`, which is `pt p z x y` in Lean. The operation `⊙` belongs to the member
`(a, b, c, s, t) = (0, 1, 0, 1, 0)` of family (I).
-/

open SkewBraces.OrderP3 Multiplicative

noncomputable section
namespace SkewBraces.NotBiSkew
open SkewBrace

variable {p : ℕ} [Fact p.Prime]

/-- The parameters `(0, 1, 0, 1, 0)` of family (I). -/
def param (p : ℕ) [Fact p.Prime] : Cp2xCpParam p := ⟨(0, 1, 0, 1, 0), mul_zero 1⟩

/-- The skew brace of the example. -/
def example3 (hp : 2 < p) : SkewBrace (CpCubed p) := braceOfRegular _ (famOne_isRegular p hp (param p))

variable (hp : 2 < p)

/-- `(z; x, y) ∘ (z'; x', y') = (z + z' + (y - x(x-1)/2) x'; x + x', y + y' + x x')`. -/
theorem circ_pt (z x y z' x' y' : ZMod p) : (example3 hp).circ (pt p z x y) (pt p z' x' y') =
    pt p (z + z' + (y - x * (x - 1) / 2) * x') (x + x') (y + y' + x * x') := by
  have h : transporter _ (famOne_isRegular p hp (param p)) (pt p z x y) =
      ⟨pt p z x y, triAut p (y - x * (x - 1) / 2) x 0⟩ :=
    transporter_eq_of_holAct _ _ ((mem_famOne p hp _ z x y _).mpr (by
      simp only [lamOne, param]; congr 1 <;> ring)) (by rw [holAct, map_one, mul_one])
  change holAct (transporter _ _ _) _ = _
  rw [h, holAct, triAut_apply, pt_mul, pt_inj]
  exact ⟨by ring, rfl, by ring⟩

theorem lambdaFun_pt (z x y z' x' y' : ZMod p) : (example3 hp).lambdaFun (pt p z x y) (pt p z' x' y') =
    pt p (z' + (y - x * (x - 1) / 2) * x') x' (y' + x * x') := by
  refine inv_mul_eq_of_eq_mul ?_
  rw [circ_pt, pt_mul, pt_inj]
  exact ⟨by ring, rfl, by ring⟩

/-- The form with first coordinate `t (x y' - y x')`. -/
def form (t : ZMod p) : TwistForm (example3 hp) where
  toFun u v := pt p (t * (toAdd u.2.2 * toAdd v.2.1 - toAdd u.2.1 * toAdd v.2.2)) 0 0
  mem_annihilator u v := by
    refine ⟨Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _, MulEquiv.ext fun w => ?_, fun w => ?_⟩ <;>
      obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p w <;> rw [lambdaAut_apply, lambdaFun_pt] <;> simp
  map_mul_left u v w := by rw [pt_mul, pt_inj]; simp; ring
  map_mul_right u v w := by rw [pt_mul, pt_inj]; simp; ring
  map_self u := by simp [mul_comm]; rfl
  map_map u v w := by
    refine (pt_inj p (z' := 0) (x' := 0) (y' := 0)).mpr ⟨?_, rfl, rfl⟩
    change t * (0 * _ - 0 * _) = 0
    simp
  map_lambda a u v := by
    obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p a
    obtain ⟨z', x', y', rfl⟩ := exists_eq_pt p u
    obtain ⟨z'', x'', y'', rfl⟩ := exists_eq_pt p v
    rw [lambdaFun_pt, lambdaFun_pt]
    refine (pt_inj p).mpr ⟨?_, rfl, rfl⟩
    change t * (x' * (y'' + x * x'') - (y' + x * x') * x'') = t * (x' * y'' - y' * x'')
    ring

theorem form_pt (t z x y z' x' y' : ZMod p) :
    (form hp t).toFun (pt p z x y) (pt p z' x' y') = pt p (t * (x * y' - y * x')) 0 0 := rfl

/-- The operation `⊙` of the twist by the form with factor `t`. -/
theorem circ_twist_pt (t z x y z' x' y' : ZMod p) :
    ((twist (form hp t)).circ ⟨pt p z x y⟩ ⟨pt p z' x' y'⟩).val =
      pt p (z + z' + (y - x * (x - 1) / 2) * x' + t * (x * y' - y * x' + x ^ 2 * x')) (x + x') (y + y' + x * x') := by
  change pt p z x y * (example3 hp).lambdaFun (pt p z x y) (pt p z' x' y') *
    (form hp t).toFun (pt p z x y) ((example3 hp).lambdaFun (pt p z x y) (pt p z' x' y')) = _
  rw [lambdaFun_pt, form_pt, pt_mul, pt_mul, pt_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- The commutator `k` of `(B, ∘)` has first coordinate `-(x y' - y x') - ½ x x' (x - x')`. -/
theorem circComm_pt (z x y z' x' y' : ZMod p) : (example3 hp).circComm (pt p z x y) (pt p z' x' y') =
    pt p (-(x * y' - y * x') - 1 / 2 * x * x' * (x - x')) 0 0 := by
  have h : (⟨pt p z x y⟩ * ⟨pt p z' x' y'⟩ : CircElem (example3 hp)) =
      ⟨pt p (-(x * y' - y * x') - 1 / 2 * x * x' * (x - x')) 0 0⟩ * (⟨pt p z' x' y'⟩ * ⟨pt p z x y⟩) :=
    CircElem.ext (by simp only [CircElem.val_mul, circ_pt, pt_inj]; exact ⟨by ring, by ring, by ring⟩)
  exact congrArg CircElem.val ((mul_assoc _ _ _).trans ((congrArg _ (mul_inv_rev _ _).symm).trans (mul_inv_eq_of_eq_mul h)))

/-- For the twist by the form with factor `t`, the commutator `k` becomes `(1 - 2t) k`. So `k_ω = -2t k`. -/
theorem circComm_twist_pt (t z x y z' x' y' : ZMod p) :
    ((twist (form hp t)).circComm ⟨pt p z x y⟩ ⟨pt p z' x' y'⟩).val =
      pt p ((1 - 2 * t) * (-(x * y' - y * x') - 1 / 2 * x * x' * (x - x'))) 0 0 := by
  have h2 := two_ne_zero_zmod p hp
  have hc (z x y z' x' y' : ZMod p) : (twist (form hp t)).circ ⟨pt p z x y⟩ ⟨pt p z' x' y'⟩ =
      ⟨pt p (z + z' + (y - x * (x - 1) / 2) * x' + t * (x * y' - y * x' + x ^ 2 * x')) (x + x') (y + y' + x * x')⟩ :=
    Twist.ext (circ_twist_pt hp t z x y z' x' y')
  have h : (⟨⟨pt p z x y⟩⟩ * ⟨⟨pt p z' x' y'⟩⟩ : CircElem (twist (form hp t))) =
      ⟨⟨pt p ((1 - 2 * t) * (-(x * y' - y * x') - 1 / 2 * x * x' * (x - x'))) 0 0⟩⟩ *
        (⟨⟨pt p z' x' y'⟩⟩ * ⟨⟨pt p z x y⟩⟩) :=
    CircElem.ext (Twist.ext (by
      simp only [CircElem.val_mul, hc, pt_inj]
      exact ⟨by field_simp; ring, by ring, by ring⟩))
  exact congrArg (fun u => u.val.val)
    ((mul_assoc _ _ _).trans ((congrArg _ (mul_inv_rev _ _).symm).trans (mul_inv_eq_of_eq_mul h)))

/-- The commutator `k` is not additive for `+`. -/
theorem circComm_not_additive : ∃ u u' v : CpCubed p, (example3 hp).circComm (u * u') v ≠
    (example3 hp).circComm u v * (example3 hp).circComm u' v := by
  refine ⟨pt p 0 1 0, pt p 0 1 0, pt p 0 1 0, fun h => one_ne_zero (α := ZMod p) ?_⟩
  rw [pt_mul, circComm_pt, circComm_pt, pt_mul, pt_inj] at h
  have h2 := two_ne_zero_zmod p hp
  have h1 := h.1
  field_simp at h1
  refine mul_left_cancel₀ h2 ?_
  linear_combination -h1

/-- The first operation of the dual: `(z + z' + ½(x y' - y x'); x + x', y + y')`. -/
theorem dual_mul_pt (z x y z' x' y' : ZMod p) :
    (⟨pt p z x y⟩ * ⟨pt p z' x' y'⟩ : Twist (form hp (1 / 2))).val =
      pt p (z + z' + 1 / 2 * (x * y' - y * x')) (x + x') (y + y') := by
  rw [Twist.val_mul, form_pt, pt_mul, pt_mul, add_zero, add_zero]

/-- The second operation of the dual: `(z + z' + ½(x y' + y x' + x x'); x + x', y + y' + x x')`. -/
theorem dual_circ_pt (z x y z' x' y' : ZMod p) :
    ((twist (form hp (1 / 2))).circ ⟨pt p z x y⟩ ⟨pt p z' x' y'⟩).val =
      pt p (z + z' + 1 / 2 * (x * y' + y * x' + x * x')) (x + x') (y + y' + x * x') := by
  have h2 := two_ne_zero_zmod p hp
  rw [circ_twist_pt, pt_inj]
  exact ⟨by field_simp; ring, rfl, rfl⟩

/-- The form with `t = ½` is the dual form of Proposition `prop:form`. -/
theorem form_isDual : (form hp (1 / 2)).IsDual := by
  refine ⟨fun h => (h mul_comm).elim, fun _ => circ_comm_iff.mpr fun ⟨u⟩ ⟨v⟩ => Twist.ext ?_⟩
  obtain ⟨z, x, y, rfl⟩ := exists_eq_pt p u
  obtain ⟨z', x', y', rfl⟩ := exists_eq_pt p v
  rw [dual_circ_pt, dual_circ_pt, pt_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- Example `ex:notbiskew`: the skew brace with `⊙` as in `circ_pt` is not bi-skew. -/
theorem not_isBiSkew : ¬ (example3 hp).IsBiSkew := fun h => by
  have h1 := DFunLike.congr_fun (isBiSkew_iff.mp h (pt p 0 1 0) (pt p 0 1 0)) (pt p 0 1 0)
  rw [MulAut.mul_apply, lambdaAut_apply, lambdaAut_apply, lambdaAut_apply, pt_mul, lambdaFun_pt, lambdaFun_pt,
    lambdaFun_pt, pt_inj] at h1
  have h2 := two_ne_zero_zmod p hp
  have h3 := h1.1
  field_simp at h3
  refine one_ne_zero (α := ZMod p) (mul_left_cancel₀ h2 ?_)
  linear_combination -h3

/-- The group `(B, ∘)` is `M₁`, and so is the first group of the dual. -/
theorem nonempty_mulEquiv_M1 (hp : 3 < p) :
    Nonempty (CircElem (example3 (by omega : 2 < p)) ≃* M1 p) ∧
      Nonempty (Twist (form (by omega : 2 < p) (1 / 2 : ZMod p)) ≃* M1 p) := by
  have hp2 : 2 < p := by omega
  obtain ⟨e⟩ := famOne_iso_M1 p hp (param p) zero_ne_one
  let i : CircElem (example3 hp2) ≃* M1 p := ((example3 hp2).circMulEquiv.trans
    (MulEquiv.subgroupCongr (toSubgroup_braceOfRegular _ _))).trans e
  have hne : IsEmpty (CircElem (example3 hp2) ≃* CpCubed p) :=
    ⟨fun j => (isEmpty_mulEquiv_CpCubed_M1 p).false (j.symm.trans i)⟩
  exact ⟨⟨i⟩, ((form_isDual hp2).exchange hp (card_CpCubed p) hne).1.map (·.trans i)⟩

end SkewBraces.NotBiSkew
