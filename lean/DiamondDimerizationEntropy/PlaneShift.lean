module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneShift.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlanePeriod
import all DiamondDimerizationEntropy.PlanePeriod
import all DiamondDimerizationEntropy.PlaneGradient
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {w m a b : ℝ} {L U : P → ℝ}

def shift (t c : ℝ) (U : P → ℝ) (p : P) := U (p.1+t,p.2) + c

theorem Lip.shift (h : Lip a b U) (t c : ℝ) : Lip a b (shift t c U) := by
  constructor
  · intro x y z
    simpa only [PlaneClass.shift, add_sub_add_right_eq_sub] using h.x (x+t) (y+t) z
  · intro x y z
    simpa only [PlaneClass.shift, add_sub_add_right_eq_sub] using h.z (x+t) y z

theorem Period.shift (h : Period w m U) (t c : ℝ) : Period w m (shift t c U) := by
  intro x z
  simp only [PlaneClass.shift, add_right_comm x w t, h (x+t) z, add_right_comm _ m c]

@[simp] theorem shift_neg (t c : ℝ) (U : P → ℝ) : shift (-t) (-c) (shift t c U) = U := by
  funext p
  simp [shift]

theorem slope_shift (t c : ℝ) (U : P → ℝ) (p : P) :
    slope (shift t c U) p = slope U (p.1+t,p.2) := by
  unfold PlaneGradient.slope shift
  dsimp only
  rw [deriv_add_const, deriv_add_const, deriv_comp_add_const (fun x => U (x,p.2)) t p.1]

private theorem row_shift (t c w : ℝ) (U L : P → ℝ) :
    row L (shift t c U) 0 w = row L U t (t+w) := by
  funext z
  simp only [row, cost, Function.comp_apply, slope_shift]
  simpa only [zero_add, add_comm w t] using
    intervalIntegral.integral_comp_add_right (fun x => L (slope U (x,z))) t (a := 0) (b := w)

variable (h : Period w m U) (hw : 0 < w) (mat : Material a b L) (lip : Lip a b U)
include h hw mat lip

theorem Period.finite_translate (t c : ℝ) :
    FiniteCost L (cell w) (PlaneClass.shift t c U) ↔ FiniteCost L (cell w) U := by
  rw [← h.finite_shift hw mat lip t, cell, finite_row mat (lip.shift t c) hw.le,
    finite_row mat lip (le_add_of_nonneg_right hw.le), row_shift]

theorem Period.energy_translate (t c : ℝ) :
    energy L (cell w) (PlaneClass.shift t c U) = energy L (cell w) U := by
  by_cases hf : FiniteCost L (cell w) U
  · have ht := (h.finite_translate hw mat lip t c).mpr hf
    rw [← h.energy_shift_eq hw mat lip t, cell, energy_row hw.le ht,
      energy_row (le_add_of_nonneg_right hw.le) ((h.finite_shift hw mat lip t).mpr hf), row_shift]
  have hs := mt (h.finite_translate hw mat lip t c).mp hf
  unfold FiniteCost IntegrableOn at hs hf
  unfold energy
  rw [integral_undef hs, integral_undef hf]

end
end DiamondDimerizationEntropy.PlaneClass
