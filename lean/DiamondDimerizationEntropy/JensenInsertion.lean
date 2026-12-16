module

/- Adapted from ice-residual-entropy/lean/IceEntropy/JensenInsertion.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section
namespace DiamondDimerizationEntropy.JensenInsertion

open Real Finset

/-- Along the segment from zero to x the derivative of the gap is nonnegative. -/
theorem log_one_add_lower (x : ℝ) (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 ≤ log (1 + x) := by
  let g := fun s : ℝ => log (1 + s * x) - (s * x - (s * x) ^ 2)
  let d := fun s : ℝ => x / (1 + s * x) - (x - 2 * (s * x) * x)
  have low (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : -(1 / 2) ≤ s * x := by
    nlinarith [hs.1, hs.2, (abs_le.mp hx).1]
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (d s) s := by
    have h : HasDerivAt (fun u : ℝ => u * x) x s := by
      simpa using (hasDerivAt_id' s).mul_const x
    have hn : 1 + s * x ≠ 0 := by linarith [low s hs]
    simpa [g, d] using! ((h.const_add 1).log hn).sub (h.sub (h.pow 2))
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => hd y (Set.Ioo_subset_Icc_self hy))
  have hp : 0 ≤ d s := by
    have hl := low s (Set.Ioo_subset_Icc_self hs)
    have hn : 0 < 1 + s * x := by linarith
    apply nonneg_of_mul_nonneg_left _ hn
    have eq : d s * (1 + s * x) = s * x ^ 2 * (1 + 2 * (s * x)) := by
      unfold d
      rw [sub_mul, div_mul_cancel₀ _ hn.ne']
      ring
    rw [eq]
    exact mul_nonneg (mul_nonneg hs.1.le (sq_nonneg _)) (by linarith)
  rw [he] at hp
  simpa [g, sub_nonneg] using hp

end DiamondDimerizationEntropy.JensenInsertion
