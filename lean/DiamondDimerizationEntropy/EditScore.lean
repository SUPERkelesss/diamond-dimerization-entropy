module

/- Adapted from ice-residual-entropy/lean/IceEntropy/EditScore.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
namespace DiamondDimerizationEntropy.LocalEdit
open Finset

@[expose] noncomputable def score (C : ℝ) (E A : Prop) [Decidable E] [Decidable A] : ℝ :=
  (if E then Real.log (1+(2*C)⁻¹) else 0) - (if A then Real.log 2 else 0)

private theorem point {C : ℝ} (hc : 0 < C) {w : ℝ} (hw : 0 ≤ w)
    (E A : Prop) [Decidable E] [Decidable A] :
    w * Real.exp (score C E A) ≤
      w + (2*C)⁻¹ * (if E then w else 0) - (2:ℝ)⁻¹ * (if A then w else 0) := by
  have hp : 0 < 1+(2*C)⁻¹ := by positivity
  have hq : 0 ≤ (2*C)⁻¹ * w := by positivity
  unfold score
  rw [Real.exp_sub]
  split_ifs <;> simp only [Real.exp_log hp,Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_zero] <;> linarith

theorem score_test {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (E A : Ω → Prop)
    [DecidablePred E] [DecidablePred A] {C : ℝ} (hc : 0 < C) (hw : ∀ x, 0 ≤ w x)
    (h : (∑ x, if E x then w x else 0) ≤ C * ∑ x, if A x then w x else 0) :
    (∑ x, w x * Real.exp (score C (E x) (A x))) ≤ ∑ x, w x := by
  refine (sum_le_sum fun x _ => point hc (hw x) (E x) (A x)).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sub_le_iff_le_add]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*C)⁻¹)).trans_eq ?_
  rw [← mul_assoc,show (2*C)⁻¹*C = (2:ℝ)⁻¹ by field_simp]

end DiamondDimerizationEntropy.LocalEdit
