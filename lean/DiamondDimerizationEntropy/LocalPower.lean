module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalPower.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalFits

/-! A fourth power cutoff. Smoothing over A⁴ fast periods and a
slow period of A¹¹ make the relative slope small even where the
cutoff itself is below the available global slack. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {d e A K n h r : ℝ}

theorem power_diff (p : 0 ≤ d) (q : 0 ≤ e) :
    |d^4-e^4| ≤ 4 * (max d e)^3 * |d-e| := by
  let w := max d e
  have dw : d ≤ w := le_max_left _ _
  have ew : e ≤ w := le_max_right _ _
  have z := p.trans dw
  have b : d+e ≤ 2*w := by linarith
  have c : d^2+e^2 ≤ 2*w^2 := by
    linarith only [pow_le_pow_left₀ p dw 2,pow_le_pow_left₀ q ew 2]
  rw [show d^4-e^4 = ((d+e)*(d^2+e^2))*(d-e) by ring,abs_mul,
    abs_of_nonneg (show 0 ≤ (d+e)*(d^2+e^2) by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul b c (by positivity) (by positivity)).trans_eq (by unfold w; ring)) (abs_nonneg _)

private theorem power_ratio (a : 1 ≤ A) (p : 0 ≤ d) (_q : 0 ≤ e) (s : |d-e| ≤ 1/A^3) :
    (max d e)^3 ≤ 8*A^3*(d^4+1/A^12) := by
  have h : 0 < A := by linarith
  have b : max d e ≤ d+1/A^3 := max_le (le_add_of_nonneg_right (by positivity))
    (by linarith only [abs_le.mp s])
  rcases le_total d (1/A^3) with l|l
  · apply (pow_le_pow_left₀ (p.trans (le_max_left d e))
      (b.trans (show d+1/A^3 ≤ 2*(1/A^3) by linarith)) 3).trans
    calc
      _ = 8*A^3*(1/A^12) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  apply (pow_le_pow_left₀ (p.trans (le_max_left d e))
      (b.trans (show d+1/A^3 ≤ 2*d by linarith)) 3).trans
  have c := (div_le_iff₀ (by positivity : 0 < A^3)).mp l
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by positivity : 0 ≤ 1/A^12)) (by positivity : 0 ≤ 8*A^3))
  linarith only [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ d^3)]

theorem cutoff_derivative (a : 1 ≤ A) (b : 1 ≤ n) (u : 0 ≤ h) (k : K ≤ A)
    (p : 0 ≤ d) (q : 0 ≤ e) (s : |d-e| ≤ K/(A^4*n)) :
    h*n*|d^4-e^4| ≤ (32*h*K/A)*(d^4+1/A^12) := by
  have z : 0 < A := by linarith
  have y : 0 < n := by linarith
  have small : |d-e| ≤ 1/A^3 := by
    refine s.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ A^3),
      mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ A^4)]
  have t := mul_le_mul (mul_le_mul_of_nonneg_left (power_ratio a p q small)
    (by norm_num : (0:ℝ) ≤ 4)) s (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((power_diff p q).trans t) (by positivity : 0 ≤ h*n)).trans_eq
    (by field_simp; ring)

theorem cutoff_budget (a : 1 ≤ A) (b : 1 ≤ n) (u : 0 ≤ h) (k : K ≤ A)
    (p : 0 ≤ d) (p' : d ≤ 1) (q : 0 ≤ e) (s : |d-e| ≤ K/(A^4*n))
    (small : 512*h*K ≤ A*r^2) {v : ℝ} (good : d ≠ 0 → v ≤ r^2/16) :
    2*(d^4*v + h*n*|d^4-e^4|) ≤ r*((1-d^4)*(r/A^12)+d^4*r) := by
  have z : 0 < A := by linarith
  have l : d^4*v ≤ d^4*(r^2/16) := by
    by_cases t : d = 0
    · simp [t]
    exact mul_le_mul_of_nonneg_left (good t) (by positivity)
  have s' : 32*h*K/A ≤ r^2/16 := (div_le_iff₀ z).mpr (by linarith)
  have m := (cutoff_derivative a b u k p q s).trans
    (mul_le_mul_of_nonneg_right s' (by positivity))
  have f : d^4 ≤ 1 := pow_le_one₀ p p'
  have r12 : (A^12)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ a)
  simp only [div_eq_mul_inv,one_mul] at l m ⊢
  linarith only [l,m,mul_le_mul_of_nonneg_left r12 (by positivity : 0 ≤ r^2*d^4),
    mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ r^2*(A^12)⁻¹),
    mul_nonneg (sq_nonneg r) (pow_nonneg p 4),mul_nonneg (sq_nonneg r)
      (by positivity : 0 ≤ (A^12)⁻¹)]

end
end DiamondDimerizationEntropy.Localize
