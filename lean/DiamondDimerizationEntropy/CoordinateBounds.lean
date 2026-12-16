module

/- Adapted from ice-residual-entropy/lean/IceEntropy/CoordinateBounds.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

public section
namespace DiamondDimerizationEntropy.CoordinateBounds
open Set MeasureTheory SlabIntegral LogGeometry

private theorem lines {f : ℝ → ℝ → ℝ} {a : ℝ}
    (hl : ∀ z, LocallyLipschitz (f z)) (hc : ∀ x, Continuous (fun z => f z x))
    (hd : ∀ᵐ z ∂volume, ∀ᵐ x ∂volume, |deriv (f z) x| ≤ a) (x y z : ℝ) :
    |f z x - f z y| ≤ a * |x-y| := by
  have hclosed : IsClosed {t | |f t x - f t y| ≤ a * |x-y|} :=
    isClosed_le ((hc x).sub (hc y)).abs continuous_const
  refine closure_minimal ?_ hclosed (Measure.dense_of_ae hd z)
  intro t ht
  change ∀ᵐ s ∂volume, |deriv (f t) s| ≤ a at ht
  obtain ⟨K,hK⟩ := (hl t).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := y) (b := x))
  have h : AbsolutelyContinuousOnInterval (f t) y x := hK.absolutelyContinuousOnInterval
  change |f t x - f t y| ≤ a * |x-y|
  rw [← h.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [ht] with s hs _
  rwa [Real.norm_eq_abs]

theorem horizontal {U : P → ℝ} {a : ℝ} (hU : LocallyLipschitz U)
    (hd : ∀ᵐ p ∂μ, |deriv (fun x => U (x,p.2)) p.1| ≤ a) (x y z : ℝ) :
    |U (x,z) - U (y,z)| ≤ a * |x-y| := by
  have hs : ∀ᵐ p ∂μ, |deriv (fun t => U (t,p.1)) p.2| ≤ a :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd
  exact lines (f := fun z x => U (x,z))
    (fun z => hU.comp (.prodMk_right z))
    (fun x => (hU.comp (.prodMk_left x)).continuous)
    (Measure.ae_ae_of_ae_prod hs) x y z

theorem vertical {U : P → ℝ} {a : ℝ} (hU : LocallyLipschitz U)
    (hd : ∀ᵐ p ∂μ, |deriv (fun z => U (p.1,z)) p.2| ≤ a) (x z t : ℝ) :
    |U (x,z) - U (x,t)| ≤ a * |z-t| :=
  lines (f := fun x z => U (x,z))
    (fun x => hU.comp (.prodMk_left x))
    (fun z => (hU.comp (.prodMk_right z)).continuous)
    (Measure.ae_ae_of_ae_prod hd) z t x

end DiamondDimerizationEntropy.CoordinateBounds
