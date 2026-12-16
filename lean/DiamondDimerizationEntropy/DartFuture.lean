module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartFuture.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DartEnergy
public import DiamondDimerizationEntropy.DartKernel
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Trail
open Finset

variable {α : Type}

theorem future (T U : Equiv.Perm α) (u v : α → ℝ) (n : ℕ) (x : α)
    (same : ∀ j < 2*n, (T^j) x = (U^j) x ∧ u ((T^j) x) = v ((U^j) x)) :
    smooth T u n ((T^n) x) = smooth U v n ((U^n) x) := by
  unfold smooth avg
  apply congrArg (· / (n:ℝ))
  refine sum_congr rfl fun i hi => ?_
  apply congrArg (· / (n:ℝ))
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have idx (P : Equiv.Perm α) :
      (P^j) ((P⁻¹^i) ((P^n) x)) = (P^(j+(n-i))) x := by
    have cancel : P⁻¹^i * P^n = P^(n-i) := by
      rw [inv_pow,inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le hi.le]
    rw [← Equiv.Perm.mul_apply (P⁻¹^i),cancel,pow_add,Equiv.Perm.mul_apply]
  rw [idx,idx]
  exact (same _ (by omega)).2

theorem smooth_step (T : Equiv.Perm α) (u : α → ℝ) (b : ∀ x, |u x| ≤ 1)
    {n : ℕ} (hn : 0 < n) (t : ℕ) (x : α) :
    |smooth T u n ((T^t) x) - smooth T u n x| ≤ 2*t/(n:ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    refine (abs_sub_le _ (smooth T u n ((T^t) x)) _).trans
      ((add_le_add (blur_next T u b hn ((T^t) x)) ih).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

end DiamondDimerizationEntropy.Trail
