module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogJacobian.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord

public section
namespace DiamondDimerizationEntropy.LogJacobian
open MeasureTheory Real Set LogGeometry SlabIntegral
noncomputable section

private def J (p : P) : P →L[ℝ] P :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![exp p.2, p.1 * exp p.2; 0, exp p.2]).toContinuousLinearMap

private theorem diff (p : P) (_ : p ∈ (univ : Set P)) :
    HasFDerivWithinAt (fun x : P => (x.1 * exp x.2, exp x.2)) (J p) univ p := by
  apply HasFDerivAt.hasFDerivWithinAt
  unfold J
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h := (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  convert! (hasFDerivAt_fst.mul h).prodMk h using 2 <;>
    simp [smul_smul, add_comm]

private theorem det (p : P) : |(J p).det| = weight p := by
  simp [J, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, weight, two_mul, exp_add, abs_of_pos (exp_pos _)]

private theorem inj : InjOn (fun p : P => (p.1 * exp p.2, exp p.2)) univ := by
  rintro ⟨x,s⟩ _ ⟨y,t⟩ _ h
  change (x * exp s, exp s) = (y * exp t, exp t) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain rfl := Real.exp_injective h₂
  exact Prod.ext (mul_right_cancel₀ (Real.exp_ne_zero s) h₁) rfl

private theorem plane : {p : P | 0 < p.2} =
    (fun p : P => (p.1 * exp p.2, exp p.2)) '' univ := by
  ext p
  constructor
  · intro hp
    refine ⟨(p.1 / p.2, log p.2), mem_univ _, ?_⟩
    change 0 < p.2 at hp
    simp [exp_log hp, div_mul_cancel₀ _ hp.ne']
  · rintro ⟨x, _, rfl⟩
    exact exp_pos _

theorem integral (f : P → ℝ) :
    (∫ p in {p : P | 0 < p.2}, f p ∂μ) =
      ∫ p, weight p * f (p.1 * exp p.2, exp p.2) ∂μ := by
  rw [plane, integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ diff inj f]
  simp only [det, smul_eq_mul, setIntegral_univ]

theorem integrable_iff (f : P → ℝ) :
    IntegrableOn f {p : P | 0 < p.2} μ ↔
      Integrable (fun p => weight p * f (p.1 * exp p.2, exp p.2)) μ := by
  rw [plane, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ MeasurableSet.univ diff inj f]
  simp only [det, smul_eq_mul, integrableOn_univ]

end
end DiamondDimerizationEntropy.LogJacobian
