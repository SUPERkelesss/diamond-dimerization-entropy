module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyArcValue.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyArc

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Real
noncomputable section

def height (a b c t : ℝ) := Real.log (max (Real.exp c) (amp a b t))

def value (a b c : ℝ) := 2 * ∫ t in (0:ℝ)..(1/2), height a b c t

theorem height_cont (a b c : ℝ) : Continuous (height a b c) :=
  (continuous_const.max (amp_continuous a b)).log
    (fun _ => ne_of_gt ((exp_pos c).trans_le (le_max_left _ _)))

theorem value_full (a b c : ℝ) : value a b c = ∫ t in (0:ℝ)..1, height a b c t := by
  have flip (t : ℝ) : height a b c (1-t) = height a b c t := by rw [height,amp_flip]; rfl
  have eq := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1/2) (height a b c) 1
  simp only [flip, sub_zero, show (1:ℝ)-1/2=1/2 by norm_num] at eq
  rw [value,two_mul,← intervalIntegral.integral_add_adjacent_intervals
    ((height_cont a b c).intervalIntegrable 0 (1/2)) ((height_cont a b c).intervalIntegrable _ 1),
    ← eq]

theorem height_eq (x y c t : ℝ) :
    height (exp x) (exp y) c t = c + line (exp (x-c)) (exp (y-c)) t := by
  have e (u : ℝ) : (exp u:ℂ) = (exp c:ℂ)*(exp (u-c):ℂ) := by
    rw [← Complex.ofReal_mul,← exp_add,show c+(u-c)=u by ring]
  have h : amp (exp x) (exp y) t = exp c * amp (exp (x-c)) (exp (y-c)) t := by
    unfold amp
    rw [e x,e y,mul_assoc,← mul_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
  rw [height,h]
  have g := mul_max_of_nonneg (1:ℝ) (amp (exp (x-c)) (exp (y-c)) t) (exp_pos c).le
  rw [mul_one] at g
  rw [← g,Real.log_mul (exp_pos _).ne' (ne_of_gt (zero_lt_one.trans_le
    (le_max_left _ _))),Real.log_exp]
  rfl

theorem value_eq (x y c : ℝ) :
    value (exp x) (exp y) c = c + mean (exp (x-c)) (exp (y-c)) := by
  rw [value_full]
  simp only [height_eq]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((line_continuous _ _).intervalIntegrable _ _),intervalIntegral.integral_const]
  simp [mean]

end
end DiamondDimerizationEntropy.Honey
