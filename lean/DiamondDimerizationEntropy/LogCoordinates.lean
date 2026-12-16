module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogCoordinates.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Coordinate change between the logarithmic plane and the upper
half-plane. Differentiability of the inverse maps preserves null sets. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogCoordinates
open MeasureTheory LogGeometry SlabIntegral Real Set
noncomputable section

def toPlane (p : P) : P := (p.1*exp p.2,exp p.2)
def fromPlane (p : P) : P := (p.1/p.2,log p.2)
def upper := {p : P | 0 < p.2}

theorem open_upper : IsOpen upper := isOpen_lt continuous_const continuous_snd

theorem toPlane_mem (p : P) : toPlane p ∈ upper := exp_pos _

@[simp] theorem from_to (p : P) : fromPlane (toPlane p) = p := by
  simp [fromPlane,toPlane,exp_ne_zero]

theorem to_from {p : P} (hp : p ∈ upper) : toPlane (fromPlane p) = p := by
  change 0 < p.2 at hp
  simp [fromPlane,toPlane,exp_log hp,hp.ne']

theorem toPlane_smooth : ContDiff ℝ 1 toPlane := by
  unfold toPlane
  fun_prop

theorem fromPlane_smooth : ContDiffOn ℝ 1 fromPlane upper := by
  have h : ∀ p ∈ upper, p.2 ≠ 0 := fun p hp => (show 0 < p.2 from hp).ne'
  exact (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn h).prodMk
    (contDiff_snd.contDiffOn.log h)

theorem toPlane_lip : LocallyLipschitz toPlane := toPlane_smooth.locallyLipschitz

theorem fromPlane_lip : LocallyLipschitzOn upper fromPlane := by
  apply fromPlane_smooth.locallyLipschitzOn
  exact convex_halfSpace_gt (f := fun p : P => p.2) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0

theorem toPlane_qmp : QuasiMeasurePreserving toPlane μ (μ.restrict upper) := by
  have hm := toPlane_smooth.continuous.measurable
  refine ⟨hm,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hn
  rw [Measure.map_apply hm hs]
  rw [Measure.restrict_apply hs] at hn
  have hd := (fromPlane_smooth.differentiableOn one_ne_zero).mono
    (inter_subset_right (s := s))
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd hn)
  exact fun p hp => ⟨toPlane p,⟨hp,toPlane_mem p⟩,from_to p⟩

theorem fromPlane_qmp : QuasiMeasurePreserving fromPlane (μ.restrict upper) μ := by
  have hm : Measurable fromPlane :=
    (measurable_fst.div measurable_snd).prodMk (Real.measurable_log.comp measurable_snd)
  refine ⟨hm,Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hn
  rw [Measure.map_apply hm hs,Measure.restrict_apply' open_upper.measurableSet]
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    μ (toPlane_smooth.differentiable one_ne_zero).differentiableOn hn)
  exact fun p hp => ⟨fromPlane p,hp.1,to_from hp.2⟩

end
end DiamondDimerizationEntropy.LogCoordinates
