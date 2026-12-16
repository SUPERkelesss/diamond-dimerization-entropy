module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartMean.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Trail
open Finset
noncomputable section
variable {α : Type} (T : Equiv.Perm α) (u : α → ℝ)

def avg (n : ℕ) (x : α) : ℝ := (∑ i ∈ range n, u ((T ^ i) x)) / n

theorem avg_next (b : ∀ x, |u x| ≤ 1) {n : ℕ} (hn : 0 < n) (x : α) :
    |avg T u n (T x) - avg T u n x| ≤ 2 / (n:ℝ) := by
  have shift (i : ℕ) : (T ^ i) (T x) = (T ^ (i+1)) x := by rw [pow_succ]; rfl
  simp only [avg,shift,← sub_div,← sum_sub_distrib]
  rw [sum_range_sub (fun i => u ((T ^ i) x)),abs_div,abs_of_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (Nat.cast_nonneg _)
  exact (add_le_add (b _) (b _)).trans_eq one_add_one_eq_two

theorem avg_bound (b : ∀ x, |u x| ≤ 1) (n : ℕ) (x : α) : |avg T u n x| ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [avg]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [avg,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => b ((T^i) x)).trans_eq ?_)
  simp

theorem avg_double (n : ℕ) (x : α) :
    avg T u (2*n) x = (avg T u n x + avg T u n ((T^n) x))/2 := by
  have shift (i : ℕ) : (T ^ (n+i)) x = (T ^ i) ((T^n) x) := by
    rw [add_comm,pow_add]
    rfl
  simp only [avg,two_mul,sum_range_add,shift,Nat.cast_add,← add_div]
  rw [← two_mul,div_mul_eq_div_div_swap]

end
end DiamondDimerizationEntropy.Trail
