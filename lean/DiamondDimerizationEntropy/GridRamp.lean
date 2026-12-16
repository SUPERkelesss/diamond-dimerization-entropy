module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridRamp.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset
noncomputable section

def ramp (l r : ℤ) (n : ℕ) (x : ℤ) : ℝ :=
  (∑ k ∈ Finset.range n, if x ∈ Icc (l-k) (r+k) then (1 : ℝ) else 0) / n

variable {l r : ℤ} {n : ℕ}

theorem ramp_nonneg (l r : ℤ) (n : ℕ) (x : ℤ) : 0 ≤ ramp l r n x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => by split <;> simp

theorem ramp_le_one (l r : ℤ) {n : ℕ} (hn : 0 < n) (x : ℤ) : ramp l r n x ≤ 1 := by
  rw [ramp, div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n), one_mul]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split <;> simp).trans_eq ?_
  simp

theorem ramp_one (hn : 0 < n) {x : ℤ} (hx : x ∈ Icc l r) : ramp l r n x = 1 := by
  rw [ramp]
  have e (k : ℕ) : x ∈ Icc (l-k) (r+k) := by
    simp only [mem_Icc] at hx ⊢
    omega
  simp [e, (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne']

theorem ramp_zero {x : ℤ} (hx : x ∉ Icc (l-n) (r+n)) : ramp l r n x = 0 := by
  rw [ramp, sum_eq_zero, zero_div]
  intro k hk
  apply ite_eq_right
  simp only [mem_Icc, mem_range] at hx hk ⊢
  omega

private theorem count (d : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n, if d = k then (1:ℝ) else 0) =
      if 0 ≤ d ∧ d < n then 1 else 0 := by
  by_cases h : 0 ≤ d
  · have e (k : ℕ) : d = k ↔ d.toNat = k := by omega
    simp only [e, sum_ite_eq, mem_range]
    simp only [show d.toNat < n ↔ 0 ≤ d ∧ d < n by omega]
  · have e (k : ℕ) : d ≠ k := by omega
    simp [h,e]

theorem ramp_diff_add (hl : l ≤ r) (hn : 0 < n) (x : ℤ) :
    (n:ℝ) * (ramp l r n (x+1) - ramp l r n x) =
      (if x ∈ Icc (l-n) (l-1) then (1:ℝ) else 0) -
      (if x ∈ Icc r (r+n-1) then 1 else 0) := by
  rw [ramp, ramp, ← sub_div, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne',
    ← sum_sub_distrib]
  have a : x ∈ Icc (l-n) (l-1) ↔ 0 ≤ l-1-x ∧ l-1-x < n := by rw [mem_Icc]; omega
  have b : x ∈ Icc r (r+n-1) ↔ 0 ≤ x-r ∧ x-r < n := by rw [mem_Icc]; omega
  simp only [a,b]
  rw [← count,← count,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [mem_Icc]
  split_ifs <;> first | omega | norm_num

theorem ramp_diff_sub (hl : l ≤ r) (hn : 0 < n) (x : ℤ) :
    (n:ℝ) * (ramp l r n (x-1) - ramp l r n x) =
      (if x ∈ Icc (r+1) (r+n) then (1:ℝ) else 0) -
      (if x ∈ Icc (l-n+1) l then 1 else 0) := by
  have h := ramp_diff_add hl hn (x-1)
  simp only [sub_add_cancel,
    show x-1 ∈ Icc (l-n) (l-1) ↔ x ∈ Icc (l-n+1) l by simp only [mem_Icc]; omega,
    show x-1 ∈ Icc r (r+n-1) ↔ x ∈ Icc (r+1) (r+n) by simp only [mem_Icc]; omega] at h
  rw [← neg_sub, mul_neg, h, neg_sub]

end
end DiamondDimerizationEntropy.Grid3
