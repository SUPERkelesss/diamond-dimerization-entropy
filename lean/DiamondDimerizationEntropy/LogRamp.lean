module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogRamp.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
public import Mathlib.Analysis.Calculus.Rademacher

/-! Affine planes and degree-one homogeneous heights in log coordinates. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogRamp
open MeasureTheory LogGeometry SlabIntegral Real
open scoped NNReal
noncomputable section

def plane (p q c : ℝ) (x : P) := c + exp x.2 * (p*x.1 - q)

def lift (h : ℝ → ℝ) (x : P) := exp x.2 * h x.1

theorem plane_lip (p q c : ℝ) : LocallyLipschitz (plane p q c) := by
  have h : ContDiff ℝ 1 (plane p q c) := by unfold plane; fun_prop
  exact h.locallyLipschitz

theorem plane_gradient (p q c : ℝ) : IsGradient (plane p q c) (fun _ => (p,q)) := by
  filter_upwards with x
  constructor
  · simpa only [plane,mul_one] using!
      (((((hasDerivAt_id' x.1).const_mul p).sub_const q).const_mul (exp x.2)).const_add c)
  · simpa only [plane,mul_comm x.1 p] using!
      (((Real.hasDerivAt_exp x.2).mul_const (p*x.1-q)).const_add c)

variable {A : ℝ≥0} {h : ℝ → ℝ}

theorem lift_lip (hl : LipschitzWith A h) : LocallyLipschitz (lift h) := by
  have he : ContDiff ℝ 1 (fun x : P => exp x.2) := by fun_prop
  exact lip_mul he.locallyLipschitz (hl.locallyLipschitz.comp
    (contDiff_fst (𝕜 := ℝ) (n := 1)).locallyLipschitz)

theorem lift_gradient (hl : LipschitzWith A h) :
    IsGradient (lift h) (base (deriv h) (fun s => s*deriv h s - h s)) := by
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ h x.1 :=
    Measure.quasiMeasurePreserving_fst.ae hl.ae_differentiableAt
  filter_upwards [hd] with x hx
  simp only [lift,base,sub_sub_cancel]
  exact ⟨hx.hasDerivAt.const_mul (exp x.2),(Real.hasDerivAt_exp x.2).mul_const (h x.1)⟩

end
end DiamondDimerizationEntropy.LogRamp
