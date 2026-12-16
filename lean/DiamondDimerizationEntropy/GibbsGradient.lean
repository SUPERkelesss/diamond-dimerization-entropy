module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsGradient.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsCoordinates
public import DiamondDimerizationEntropy.GibbsAverage
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def slope (n : ℕ) (h : Tilt) : Tilt := target (cube 0 n) h

theorem slope_eq (n : ℕ) (h : Tilt) (i : Fin 4) :
    slope n h i = ∑ X : Table diamond (cube 0 n),
      density diamond (cube 0 n) h X * empirical n X.val i := by
  simp only [slope,target,expectation,empirical,← mul_div_assoc,← sum_div]

theorem slope_range (n : ℕ) (h : Tilt) (i : Fin 4) :
    0 ≤ slope n h i ∧ slope n h i ≤ 1 := by
  have pos (X : Table diamond (cube 0 n)) : 0 ≤ density diamond (cube 0 n) h X :=
    div_nonneg (Real.exp_pos _).le (part_pos _ _ _).le
  rw [slope_eq]
  exact ⟨sum_nonneg fun X _ => mul_nonneg (pos X) (empirical_range n X.val i).1,
    (sum_le_sum fun X _ => mul_le_of_le_one_right (pos X) (empirical_range n X.val i).2).trans_eq
      (sum_density _ _ _)⟩

theorem slope_sum (n : ℕ) (h : Tilt) : ∑ i, slope n h i = 1 := by
  simp only [slope_eq]
  rw [sum_comm]
  simp only [← mul_sum,empirical_sum,← sum_mul,sum_density,one_mul]

theorem pressure_support (n : ℕ) (h k : Tilt) :
    pressure n h + (∑ i, (k i-h i)*slope n h i) ≤ pressure n k := by
  let D := cube 0 n
  have eq : (∑ i, (k i-h i)*slope n h i) =
      expectation diamond D h (fun X => energy D k X - energy D h X) / vol n := by
    simp only [slope,target,expectation,← mul_div_assoc,← sum_div]
    apply congrArg (· / vol n)
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    have expand (u : Tilt) : energy D u X.val = ∑ i, u i * totalAt D i X.val := by
      unfold energy totalAt
      rw [sum_comm]
      simp only [mul_sum]
    rw [expand,expand,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_mul,mul_left_comm]
  rw [eq,pressure,pressure,← add_div,div_le_div_iff_of_pos_right (vol_pos n)]
  apply log_compare (fun X : Table diamond D => energy D h X.val)
    (fun X => energy D k X.val - energy D h X.val)
  simp only [add_sub_cancel,freeLog,Real.exp_log (part_pos _ _ _)]
  exact le_rfl

end
end DiamondDimerizationEntropy.PairGraph
