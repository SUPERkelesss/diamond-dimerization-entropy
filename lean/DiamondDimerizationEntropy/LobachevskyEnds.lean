module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LobachevskyEnds.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.Lobachevsky
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Lobachevsky
open Real Set MeasureTheory intervalIntegral
noncomputable section

private def g (t : ℝ) := -log (2 * sin (π*t))

theorem f_zero : f 0 = 0 := by simp [f]

private theorem reflect_sum (t : ℝ) : f (1-t) + f t = f 1 := by
  have e : f t = ∫ u in 1-t..1, g u := by
    have h := integral_comp_sub_left (a := 0) (b := t) g 1
    have r (x : ℝ) : g (1-x) = g x := by
      simp [g,mul_sub,sin_pi_sub]
    simp only [r,sub_zero] at h
    exact h
  rw [e]
  exact integral_add_adjacent_intervals (integrable 0 _) (integrable _ 1)

private theorem doubling (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    g (2*t) = g t + g (1/2-t) := by
  have pos (u : ℝ) (hu : 0 < u) (hu' : u < 1) : 0 < 2*sin (π*u) :=
    mul_pos two_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu)
      (by simpa using mul_lt_mul_of_pos_left hu' pi_pos))
  have e : 2*sin (π*(2*t)) = (2*sin (π*t))*(2*sin (π*(1/2-t))) := by
    rw [show π*(2*t) = 2*(π*t) by ring, sin_two_mul,
      show π*(1/2-t) = π/2-π*t by ring,sin_pi_div_two_sub]
    ring
  unfold g
  rw [e,log_mul (pos t ht.1 (by linarith [ht.2])).ne'
    (pos _ (by linarith [ht.2]) (by linarith [ht.1])).ne',neg_add]

theorem f_one : f 1 = 0 := by
  have ig : IntervalIntegrable (fun t => g (1/2-t)) volume 0 (1/2) := by
    simpa [g] using ((integrable 0 (1/2)).comp_sub_left (1/2)).symm
  have e : (∫ t in (0:ℝ)..1/2, g (2*t)) = ∫ t in (0:ℝ)..1/2, g t + g (1/2-t) := by
    apply intervalIntegral.integral_congr_ae
    have zero : ∀ᵐ t : ℝ ∂volume, t ≠ 1/2 := by simp [ae_iff]
    filter_upwards [zero] with t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact fun h => doubling t ⟨h.1,lt_of_le_of_ne h.2 ht⟩
  rw [integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0),
    integral_add (show IntervalIntegrable g volume 0 (1/2) from integrable _ _) ig,
    integral_comp_sub_left g,sub_self,sub_zero,mul_zero,show (2:ℝ)*(1/2)=1 by norm_num,
    smul_eq_mul] at e
  change (2:ℝ)⁻¹ * f 1 = f (1/2) + f (1/2) at e
  have h := reflect_sum (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  linarith

theorem mirror (t : ℝ) (_ht : t ∈ Set.Icc 0 1) : f (1-t) = -f t := by
  linarith only [reflect_sum t,f_one]

end
end DiamondDimerizationEntropy.Lobachevsky
