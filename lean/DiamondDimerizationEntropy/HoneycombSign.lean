module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneycombSign.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The saturated honeycomb face, diamond-facets §4. The only input
about optimization is the first-variation sine relation for |j| < 1. -/

public section
namespace DiamondDimerizationEntropy.HoneycombSign
open Real
noncomputable section

variable {x y z : ℝ}

private theorem product (u v : ℝ) :
    cos (u-v) * cos (u+v) = cos u ^ 2 - sin v ^ 2 := by
  rw [cos_sub, cos_add]
  calc
    _ = cos u ^ 2 * cos v ^ 2 - sin u ^ 2 * sin v ^ 2 := by ring
    _ = _ := by rw [cos_sq' v, cos_sq' u]; ring

theorem sine_identity (hs : x+y+z = 1) :
    sin (π*y) * sin (π*z) = cos (π*x/2)^2 - sin (π*(y-z)/2)^2 := by
  have he := congrArg (fun t : ℝ => π*t) hs
  rw [show π*y = π/2 - (π*x/2 - π*(y-z)/2) by linarith,
      show π*z = π/2 - (π*x/2 + π*(y-z)/2) by linarith,
      sin_pi_div_two_sub, sin_pi_div_two_sub, product]

theorem interior (hs : x+y+z = 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hj : y-z ≠ 0) (hj' : |y-z| < 1)
    (h : sin (π*x)^2 = sin (π*y) * sin (π*z)) : x < 1/3 := by
  have hp := pi_pos
  obtain ⟨hl,hu⟩ := abs_lt.mp hj'
  have hn : sin (π*(y-z)/2) ≠ 0 := by
    rcases lt_or_gt_of_ne hj with hn | hn
    · exact (sin_neg_of_neg_of_neg_pi_lt
        (by linarith [mul_lt_mul_of_pos_left hn hp])
        (by linarith [mul_lt_mul_of_pos_left hl hp])).ne
    · exact (sin_pos_of_pos_of_lt_pi
        (by linarith [mul_lt_mul_of_pos_left hn hp])
        (by linarith [mul_lt_mul_of_pos_left hu hp])).ne'
  rw [show π*x = 2*(π*x/2) by ring, sin_two_mul, sine_identity hs] at h
  by_contra! hx
  have hsin : 1/2 ≤ sin (π*x/2) := by
    rw [← sin_pi_div_six]
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith
    · linarith [mul_le_mul_of_nonneg_left (show x ≤ 1 by linarith) hp.le]
    · linarith [mul_le_mul_of_nonneg_left hx hp.le]
  have hsq : 1 ≤ 4 * sin (π*x/2)^2 := by nlinarith
  nlinarith only [h, sq_pos_of_ne_zero hn,
    mul_le_mul_of_nonneg_right hsq (sq_nonneg (cos (π*x/2)))]

theorem endpoint (hs : x+y+z = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hj : |y-z| = 1) : (y+z-2*x)/3 = 1/3 := by
  rcases le_total 0 (y-z) with h | h
  · rw [abs_of_nonneg h] at hj
    linarith
  · rw [abs_of_nonpos h] at hj
    linarith

/-- x,y,z are a₀,a₁,a₂ when a₃ = 1. -/
theorem transverse_pos (hs : x+y+z = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hj : y-z ≠ 0) (h : |y-z| < 1 → sin (π*x)^2 = sin (π*y) * sin (π*z)) :
    0 < (y+z-2*x)/3 := by
  have bound : |y-z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases bound.eq_or_lt with he | hi
  · rw [endpoint hs hx hy hz he]
    norm_num
  · linarith [interior hs hy hz hj hi (h hi)]

end
end DiamondDimerizationEntropy.HoneycombSign
