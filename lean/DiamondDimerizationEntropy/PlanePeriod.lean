module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlanePeriod.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneClass
import all DiamondDimerizationEntropy.PlaneGradient
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {w m a b : ℝ} {L U : P → ℝ}

theorem Period.slope_add (h : Period w m U) (x z : ℝ) :
    slope U (x+w,z) = slope U (x,z) := by
  have hx : (fun t => U (t+w,z)) = fun t => U (t,z)+m := funext fun t => h t z
  have hz : (fun t => U (x+w,t)) = fun t => U (x,t)+m := funext fun t => h x t
  unfold PlaneGradient.slope
  dsimp only
  rw [← deriv_comp_add_const (fun t => U (t,z)) w x, hx, hz, deriv_add_const, deriv_add_const]

theorem Period.cost_add (h : Period w m U) (L : P → ℝ) (x z : ℝ) :
    cost L U (x+w,z) = cost L U (x,z) := by
  simp only [cost, Function.comp_apply, h.slope_add]

theorem Period.multiple (h : Period w m U) (n : ℕ) :
    Period (n*w) (n*m) U := by
  intro x z
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih, add_mul, one_mul, add_assoc]

variable (h : Period w m U) (hw : 0 < w) (mat : Material a b L) (lip : Lip a b U)

private def row (L U : P → ℝ) (l r z : ℝ) := ∫ x in l..r, cost L U (x,z)

include mat lip in
private theorem row_int (z l r : ℝ) :
    IntervalIntegrable (fun x => cost L U (x,z)) volume l r := by
  obtain ⟨B,hB⟩ := (LogLocal.compact_rect a b).exists_bound_of_continuousOn mat.cont.continuousOn
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound (by rw [uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    ((measurable_cost mat lip).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    B (.of_forall fun x => hB _ (lip.mem mat.x.le mat.z.le (x,z)))

include mat lip in
private theorem finite_row {l r : ℝ} (hl : l ≤ r) :
    FiniteCost L (Ico l r ×ˢ Ioi 0) U ↔ IntegrableOn (row L U l r) (Ioi 0) := by
  unfold FiniteCost IntegrableOn μ
  rw [← Measure.prod_restrict, integrable_prod_iff' (measurable_cost mat lip).aestronglyMeasurable]
  have hi (z : ℝ) : IntegrableOn (fun x => cost L U (x,z)) (Ico l r) := by
    rw [← integrableOn_Icc_iff_integrableOn_Ico, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp (row_int mat lip z l r)
  unfold IntegrableOn at hi
  rw [and_iff_right (Filter.Eventually.of_forall hi)]
  apply iff_of_eq
  congr 1
  funext z
  simp only [Real.norm_eq_abs, abs_of_nonneg (nonnegative mat lip _), row,
    intervalIntegral.integral_of_le hl, integral_Ico_eq_integral_Ioc]

private theorem energy_row {l r : ℝ} (hl : l ≤ r)
    (hf : FiniteCost L (Ico l r ×ˢ Ioi 0) U) :
    energy L (Ico l r ×ˢ Ioi 0) U = ∫ z in Ioi 0, row L U l r z := by
  unfold FiniteCost IntegrableOn μ at hf
  unfold energy μ
  rw [← Measure.prod_restrict] at hf ⊢
  rw [integral_prod_symm _ hf]
  simp only [row, intervalIntegral.integral_of_le hl, integral_Ico_eq_integral_Ioc]

include h hw mat lip

theorem Period.finite_shift (l : ℝ) :
    FiniteCost L (Ico l (l+w) ×ˢ Ioi 0) U ↔ FiniteCost L (cell w) U := by
  rw [cell, finite_row mat lip (le_add_of_nonneg_right hw.le), finite_row mat lip hw.le]
  have he : row L U l (l+w) = row L U 0 w := by
    funext z
    have hp : Function.Periodic (fun x => cost L U (x,z)) w := fun x => h.cost_add L x z
    simpa only [row,zero_add] using hp.intervalIntegral_add_eq l 0
  rw [he]

theorem Period.energy_shift (l : ℝ) (hf : FiniteCost L (cell w) U) :
    energy L (Ico l (l+w) ×ˢ Ioi 0) U = energy L (cell w) U := by
  rw [cell, energy_row (le_add_of_nonneg_right hw.le) ((h.finite_shift hw mat lip l).mpr hf),
    energy_row hw.le hf]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  have hp : Function.Periodic (fun x => cost L U (x,z)) w := fun x => h.cost_add L x z
  simpa only [row,zero_add] using hp.intervalIntegral_add_eq l 0

theorem Period.energy_shift_eq (l : ℝ) :
    energy L (Ico l (l+w) ×ˢ Ioi 0) U = energy L (cell w) U := by
  by_cases hf : FiniteCost L (cell w) U
  · exact h.energy_shift hw mat lip l hf
  have hs := mt (h.finite_shift hw mat lip l).mp hf
  unfold FiniteCost IntegrableOn at hs hf
  unfold energy
  rw [integral_undef hs, integral_undef hf]

omit hw in
private theorem row_multiple (n : ℕ) :
    row L U 0 (n*w) = fun z => (n : ℝ) * row L U 0 w z := by
  funext z
  have hp : Function.Periodic (fun x => cost L U (x,z)) w := fun x => h.cost_add L x z
  simpa [zsmul_eq_mul, row] using hp.intervalIntegral_add_zsmul_eq (n : ℤ) 0 (row_int mat lip z)

theorem Period.finite_multiple {n : ℕ} (hn : 0 < n) :
    FiniteCost L (cell (n*w)) U ↔ FiniteCost L (cell w) U := by
  rw [cell, cell, finite_row mat lip (by positivity), finite_row mat lip hw.le,
    row_multiple h mat lip n]
  constructor
  · intro hi
    have h0 : (n : ℝ) ≠ 0 := by positivity
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ h0, one_mul] using hi.const_mul (n : ℝ)⁻¹
  · exact fun hi => hi.const_mul _

theorem Period.energy_multiple {n : ℕ} (hn : 0 < n) (hf : FiniteCost L (cell w) U) :
    energy L (cell (n*w)) U = n * energy L (cell w) U := by
  rw [cell, cell, energy_row (by positivity : (0 : ℝ) ≤ n*w) ((h.finite_multiple hw mat lip hn).mpr hf),
    energy_row hw.le hf, row_multiple h mat lip n, integral_const_mul]

end
end DiamondDimerizationEntropy.PlaneClass
