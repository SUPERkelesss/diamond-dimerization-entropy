module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogTranslate.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Group.Prod

/-! Translation in log height corresponds to simultaneous dilation
of both Euclidean coordinates and of the perturbation height. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogTranslate
open MeasureTheory LogGeometry SlabIntegral Real
noncomputable section

def shift (k : ℝ) (x : P) : P := (x.1,x.2-k)

theorem preserving (k : ℝ) : MeasurePreserving (shift k) μ μ :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_sub_right volume k)

theorem ae_shift {p : P → Prop} (k : ℝ) (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, p (shift k x) :=
  (preserving k).quasiMeasurePreserving.ae h

theorem gradient_shift {U : P → ℝ} {d : LogGeometry.Field} (k : ℝ) (h : IsGradient U d) :
    IsGradient (fun x => exp k * U (shift k x)) (d ∘ shift k) := by
  unfold IsGradient at *
  filter_upwards [ae_shift k h] with x hx
  have e : exp k * exp (x.2-k) = exp x.2 := by rw [← exp_add,add_sub_cancel]
  have hs := hx.1.const_mul (exp k)
  have hl := (HasDerivAt.comp_sub_const x.2 k hx.2).const_mul (exp k)
  simp only [shift,← mul_assoc,e] at hs hl
  exact ⟨hs,hl⟩

theorem compact_shift {d : LogGeometry.Field} (k : ℝ) (hd : d ∈ compactTests) :
    d ∘ shift k ∈ compactTests := by
  obtain ⟨md,U,hu,lu,du⟩ := hd
  have hs : HasCompactSupport (U ∘ shift k) := by
    have eq : shift k = (Homeomorph.addRight ((0,-k) : P) : P → P) := by
      funext x
      change (x.1,x.2-k) = (x.1+0,x.2+ -k)
      simp [sub_eq_add_neg]
    rw [eq]
    exact hu.comp_homeomorph _
  have ls : ContDiff ℝ 1 (shift k) := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have lc : ContDiff ℝ 1 (fun _ : P => exp k) := contDiff_const
  exact ⟨md.comp (preserving k).measurable,fun x => exp k * U (shift k x),hs.mul_left,
    lip_mul lc.locallyLipschitz (lu.comp ls.locallyLipschitz),gradient_shift k du⟩

end
end DiamondDimerizationEntropy.LogTranslate
