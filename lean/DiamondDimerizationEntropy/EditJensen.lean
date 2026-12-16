module

/- Adapted from ice-residual-entropy/lean/IceEntropy/EditJensen.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.LocalEdit
open Finset

theorem jensen {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (g : Ω → ℝ) {a : ℝ}
    (hp : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1)
    (h : (∑ x, p x * Real.exp (g x)) ≤ Real.exp a) :
    ∑ x, p x * g x ≤ a := by
  have bound : (∑ x, p x * (g x - a + 1)) ≤ 1 := by
    refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (g x - a)) (hp x))).trans ?_
    simp only [Real.exp_sub,div_eq_mul_inv,← mul_assoc,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos a),one_mul]
    exact h
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,sum,one_mul] at bound
  linarith

theorem tilted {Ω : Type} [Fintype Ω] (p w : Ω → ℝ) (g : Ω → ℝ) {a : ℝ}
    (hp : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1)
    (h : (∑ x, w x * Real.exp (g x)) ≤ ∑ x, w x)
    (dominates : ∀ x, p x * (∑ y, w y) ≤ Real.exp a * w x)
    (pos : 0 < ∑ y, w y) : ∑ x, p x * g x ≤ a := by
  apply jensen p g hp sum
  apply le_of_mul_le_mul_right _ pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos a).le)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_right_comm,← mul_assoc (Real.exp a)]
  exact mul_le_mul_of_nonneg_right (dominates x) (Real.exp_pos _).le

end DiamondDimerizationEntropy.LocalEdit
