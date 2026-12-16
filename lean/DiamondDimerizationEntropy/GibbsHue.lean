module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsHue.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridColor
public import DiamondDimerizationEntropy.EditJensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section
namespace DiamondDimerizationEntropy
open Finset Grid3

theorem Grid3.hue_linear (r : ℕ) (S : Finset Cell) (g : Cell → ℝ) (A B : ℝ)
    (h : ∀ T : Finset Cell, T ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (cube x r) (cube y r)) →
      ∑ x ∈ T, g x ≤ A + T.card*B) :
    ∑ x ∈ S, g x ≤ (2*(r:ℝ)+1)^3*A + S.card*B := by
  rw [← sub_le_iff_le_add]
  have shift (T : Finset Cell) : (∑ x ∈ T, (g x - B)) = (∑ x ∈ T, g x) - T.card*B := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [← shift]
  refine hue_sum r S _ fun T hs hd => ?_
  rw [shift,sub_le_iff_le_add]
  exact h T hs hd

theorem PairGraph.log_compare {Ω : Type} [Fintype Ω] [Nonempty Ω] (u v : Ω → ℝ)
    {B : ℝ} (h : ∑ x, Real.exp (u x + v x) ≤ Real.exp B) :
    Real.log (∑ x, Real.exp (u x)) +
      (∑ x, Real.exp (u x) / (∑ y, Real.exp (u y)) * v x) ≤ B := by
  have pos : 0 < ∑ x, Real.exp (u x) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [← le_sub_iff_add_le']
  apply LocalEdit.jensen (fun x => Real.exp (u x) / (∑ y, Real.exp (u y))) v
    (fun _ => div_nonneg (Real.exp_pos _).le pos.le)
  · simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  · simp only [div_mul_eq_mul_div,← Real.exp_add]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,Real.exp_sub,Real.exp_log pos]
    exact div_le_div_of_nonneg_right h pos.le

end DiamondDimerizationEntropy
