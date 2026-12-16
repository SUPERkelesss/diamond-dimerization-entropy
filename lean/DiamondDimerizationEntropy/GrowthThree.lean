module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GrowthThree.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

public section
namespace DiamondDimerizationEntropy.GrowthThree

theorem density (a : ℕ → ℕ) (k n : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a 0)
    (step : ∀ j < n, (a j)^2 ≤ (k * (a (j+1) - a j))^3) :
    (n+1)^3 ≤ (7*k)^3 * a n := by
  induction n with
  | zero =>
    calc
      (0+1)^3 ≤ (7*1)^3 * 1 := by decide
      _ ≤ (7*k)^3 * a 0 := by gcongr
  | succ n ih =>
    have hn := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
    let d := a (n+1) - a n
    have inc : 7*(n+1)^2 ≤ (7*k)^3 * d := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
      calc
        (7*(n+1)^2)^3 = 7^3 * ((n+1)^3)^2 := by ring
        _ ≤ 7^3 * ((7*k)^3 * a n)^2 := by gcongr
        _ = 7^3 * ((7*k)^3)^2 * (a n)^2 := by ring
        _ ≤ 7^3 * ((7*k)^3)^2 * (k*d)^3 := Nat.mul_le_mul_left _ (step n (Nat.lt_succ_self n))
        _ = ((7*k)^3 * d)^3 := by ring
    have mon : a n ≤ a (n+1) := by
      by_contra! h
      have hz : d = 0 := Nat.sub_eq_zero_of_le h.le
      rw [hz,mul_zero] at inc
      exact (Nat.not_lt_of_ge inc) (by positivity)
    calc
      (n.succ+1)^3 ≤ (n+1)^3 + 7*(n+1)^2 := by
        exact (Nat.le_add_right _ (4*n^2+5*n)).trans_eq (by rw [Nat.succ_eq_add_one]; ring)
      _ ≤ (7*k)^3 * a n + (7*k)^3 * d := Nat.add_le_add hn inc
      _ = (7*k)^3 * a (n+1) := by rw [← Nat.mul_add, Nat.add_sub_of_le mon]

end DiamondDimerizationEntropy.GrowthThree
