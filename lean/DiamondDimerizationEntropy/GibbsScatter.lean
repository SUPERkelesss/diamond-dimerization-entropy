module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsScatter.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsDemand
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

theorem trial_upper (N d : ℕ) (h a : Tilt) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    trial (cube 0 N) h d a ≤ (∑ i, deviation N d h a i) + 4*(1-vol (N-d)/vol N) := by
  let D := cube 0 N
  let I := cube 0 (N-d)
  have sub : I ⊆ D := cube_mono 0 (Nat.sub_le N d)
  let f := fun x => expectation diamond D h (fun X => noise d (centered a X) x)
  have bound (x : Cell) : f x ≤ 4 := by
    calc
      _ ≤ ∑ X : Table diamond D, density diamond D h X * 4 := by
        refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_
          (div_nonneg (Real.exp_pos _).le (part_pos _ _ _).le)
        simp only [piece_abs]
        refine (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans_eq (by simp)
        rw [abs_le]
        constructor <;> linarith only [empirical_range d (piece d x X.val) i, ha i]
      _ = _ := by rw [← sum_mul,sum_density,one_mul]
  have all : trial D h d a = (∑ x ∈ D, f x)/vol N := by
    simp only [trial,f,expectation,scatter,mul_sum]
    rw [sum_comm]
    rfl
  have inner : (∑ x ∈ I, f x)/vol N = ∑ i, deviation N d h a i := by
    simp only [f,expectation,piece_abs,mul_sum,deviation,← sum_div]
    apply congrArg (· / vol N)
    rw [sum_comm (s := univ) (t := cube 0 (N-d))]
    exact sum_congr rfl fun x _ => sum_comm
  have outer : (∑ x ∈ D \ I, f x)/vol N ≤ 4*(1-vol (N-d)/vol N) := by
    refine (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => bound x))
      (vol_pos N).le).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    change (vol N - vol (N-d))*4/vol N = _
    have hp := vol_pos N
    field_simp
  rw [all,← sum_sdiff sub,add_div,inner,add_comm]
  exact add_le_add le_rfl outer

end DiamondDimerizationEntropy.PairGraph
