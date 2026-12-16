module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlabIntegral.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separated integrands and the cost of a translated rectangle. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SlabIntegral
open MeasureTheory Set
noncomputable section

abbrev μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

theorem product {u v : ℝ} {f c : ℝ → ℝ} (hf : IntegrableOn f (Icc u v))
    (hc : Integrable c) :
    Integrable (fun x : ℝ × ℝ => (Icc u v).indicator f x.1 * c x.2) μ ∧
      (∫ x, (Icc u v).indicator f x.1 * c x.2 ∂μ) =
        (∫ t, c t) * ∫ s in Icc u v, f s := by
  refine ⟨(hf.integrable_indicator measurableSet_Icc).mul_prod hc, ?_⟩
  rw [μ, integral_prod_mul, integral_indicator measurableSet_Icc, mul_comm]

def reserveCost (R D k : ℝ) (x : ℝ × ℝ) :=
  (Icc (-R) R ×ˢ Icc (k-R) (k+R)).indicator (fun x => 2*D*Real.exp (2*x.2)) x

private theorem on_box (R D k : ℝ) :
    IntegrableOn (fun x : ℝ × ℝ => 2*D*Real.exp (2*x.2))
      (Icc (-R) R ×ˢ Icc (k-R) (k+R)) μ :=
  (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_snd))).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem reserve_integrable (R D k : ℝ) : Integrable (reserveCost R D k) μ :=
  (on_box R D k).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)

theorem reserve_bound {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (k : ℝ) :
    (∫ x, reserveCost R D k x ∂μ) ≤ 8*R^2*D*Real.exp (2*R) * Real.exp (2*k) := by
  let S := Icc (-R) R ×ˢ Icc (k-R) (k+R)
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have fin : μ S < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  unfold reserveCost
  rw [integral_indicator hs]
  calc
    _ ≤ ∫ _ in S, 2*D*Real.exp (2*(k+R)) ∂μ := by
      refine setIntegral_mono_on (on_box R D k) (integrableOn_const fin.ne) hs ?_
      intro x hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx.2.2 (by norm_num))) (by positivity)
    _ = _ := by
      unfold S
      rw [setIntegral_const, Measure.real, μ, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_add 2 k R, Real.exp_add]
      ring

theorem exists_reserve_bound {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, (∫ x, reserveCost R D k x ∂μ) ≤ C * Real.exp (2*k) :=
  ⟨8*R^2*D*Real.exp (2*R), by positivity, reserve_bound hR hD⟩

end
end DiamondDimerizationEntropy.SlabIntegral
