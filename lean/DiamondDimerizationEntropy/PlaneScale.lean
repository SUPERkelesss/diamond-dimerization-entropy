module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneScale.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneClass
import all DiamondDimerizationEntropy.PlaneGradient
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral PlaneGradient
noncomputable section

def scale (r : ℝ) (U : P → ℝ) (p : P) := r * U (p.1/r,p.2/r)

variable {r s a b w m : ℝ} {U : P → ℝ}

theorem Lip.scale (h : Lip a b U) (hr : 0 < r) : Lip a b (scale r U) := by
  have aux {x y A B c : ℝ} (h : |A-B| ≤ c*|x/r-y/r|) :
      |r*A-r*B| ≤ c*|x-y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left h hr.le).trans_eq ?_
    rw [← sub_div, abs_div, abs_of_pos hr]
    field_simp
  exact ⟨fun x y z => aux (h.x _ _ (z/r)), fun x z t => aux (h.z (x/r) _ _)⟩

theorem Period.scale (h : Period w m U) (hr : 0 < r) :
    Period (r*w) (r*m) (scale r U) := by
  intro x z
  simp only [PlaneClass.scale, add_div, mul_div_cancel_left₀ _ hr.ne', h _ _, mul_add]

@[simp] theorem scale_one (U : P → ℝ) : scale 1 U = U := by
  funext p
  simp [scale]

theorem scale_mul (r s : ℝ) (U : P → ℝ) : scale (r*s) U = scale r (scale s U) := by
  funext p
  simp only [scale, div_div, mul_assoc]

private theorem deriv_scale (hr : 0 < r) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t => r * f (t/r)) x = deriv f (x/r) := by
  simp only [div_eq_inv_mul, deriv_const_mul_field, deriv_comp_mul_left,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem slope_scale (hr : 0 < r) (U : P → ℝ) (p : P) :
    slope (scale r U) p = slope U (p.1/r,p.2/r) := by
  unfold PlaneGradient.slope scale
  dsimp only
  rw [deriv_scale hr (fun x => U (x,p.2/r)), deriv_scale hr (fun z => U (p.1/r,z))]

private theorem ind_scale (hr : 0 < r) (L U : P → ℝ) (l u : ℝ) :
    (Ico (r*l) (r*u) ×ˢ Ioi (0:ℝ)).indicator (cost L (scale r U)) =
      fun p : P => (Ico l u ×ˢ Ioi (0:ℝ)).indicator (cost L U) (r⁻¹ • p) := by
  funext p
  have e : r⁻¹ • p = (p.1/r,p.2/r) := by
    ext <;> simp [div_eq_inv_mul]
  have eq : (p.1/r,p.2/r) ∈ Ico l u ×ˢ Ioi (0:ℝ) ↔
      p ∈ Ico (r*l) (r*u) ×ˢ Ioi (0:ℝ) := by
    simp only [mem_prod, mem_Ico, mem_Ioi, le_div_iff₀ hr, div_lt_iff₀ hr,
      lt_div_iff₀ hr, zero_mul, mul_comm l r, mul_comm u r]
  simp only [e, indicator, eq, cost, Function.comp_apply, slope_scale hr]
  split_ifs <;> rfl

theorem finite_scale_strip (hr : 0 < r) (L U : P → ℝ) (l u : ℝ) :
    FiniteCost L (Ico (r*l) (r*u) ×ˢ Ioi 0) (scale r U) ↔
      FiniteCost L (Ico l u ×ˢ Ioi 0) U := by
  unfold FiniteCost
  rw [← integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ioi),
    ind_scale hr, integrable_comp_smul_iff μ _ (inv_ne_zero hr.ne'),
    integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ioi)]

theorem energy_scale_strip (hr : 0 < r) (L U : P → ℝ) (l u : ℝ) :
    energy L (Ico (r*l) (r*u) ×ˢ Ioi 0) (scale r U) =
      r^2 * energy L (Ico l u ×ˢ Ioi 0) U := by
  unfold energy
  rw [← integral_indicator (measurableSet_Ico.prod measurableSet_Ioi),
    ind_scale hr, Measure.integral_comp_inv_smul_of_nonneg μ _ hr.le,
    integral_indicator (measurableSet_Ico.prod measurableSet_Ioi)]
  simp [Module.finrank_prod, smul_eq_mul]

theorem finite_scale (hr : 0 < r) (L U : P → ℝ) (w : ℝ) :
    FiniteCost L (cell (r*w)) (scale r U) ↔ FiniteCost L (cell w) U := by
  simpa only [cell, mul_zero] using finite_scale_strip hr L U 0 w

theorem energy_scale (hr : 0 < r) (L U : P → ℝ) (w : ℝ) :
    energy L (cell (r*w)) (scale r U) = r^2 * energy L (cell w) U := by
  simpa only [cell, mul_zero] using energy_scale_strip hr L U 0 w

end
end DiamondDimerizationEntropy.PlaneClass
