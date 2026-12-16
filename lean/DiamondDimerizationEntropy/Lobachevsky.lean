module

/- Adapted from ice-residual-entropy/lean/IceEntropy/Lobachevsky.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneycombInterior
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The normalized Lobachevsky primitive for the saturated honeycomb face.
The log singularities are integrable because the argument is analytic. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Lobachevsky
open Real Set MeasureTheory HoneycombInterior HoneycombStationary
noncomputable section

def f (t : ℝ) : ℝ := ∫ u in 0..t, -log (2 * sin (π*u))

theorem integrable (a b : ℝ) :
    IntervalIntegrable (fun u => -log (2 * sin (π*u))) volume a b := by
  have h : AnalyticOnNhd ℝ (fun u : ℝ => 2 * sin (π*u)) (uIcc a b) := by
    intro x _
    exact analyticAt_const.mul (analyticAt_sin.comp (analyticAt_const.mul analyticAt_id))
  exact h.meromorphicOn.intervalIntegrable_log.neg

theorem cont : ContinuousOn f (Icc 0 1) := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.continuousOn_primitive_interval' (integrable 0 1) left_mem_uIcc

theorem slope (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Slope f t := by
  have hp : 0 < 2 * sin (π*t) :=
    mul_pos two_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
      (by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos))
  apply intervalIntegral.integral_hasDerivAt_right (integrable 0 t)
  · have hm : Measurable (fun u : ℝ => -log (2 * sin (π*u))) := by fun_prop
    exact hm.aestronglyMeasurable.stronglyMeasurableAtFilter
  · have hc : ContinuousAt (fun u : ℝ => 2 * sin (π*u)) t := by fun_prop
    exact (hc.log hp.ne').neg

theorem transverse_pos {x y z : ℝ} (hs : x+y+z = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hj : y-z ≠ 0)
    (hm : Maximizes f x y z) : 0 < (y+z-2*x)/3 :=
  HoneycombInterior.transverse_pos hs hx hy hz hj cont slope hm

end
end DiamondDimerizationEntropy.Lobachevsky
