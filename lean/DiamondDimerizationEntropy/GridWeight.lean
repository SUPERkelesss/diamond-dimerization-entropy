module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridWeight.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridRamp
import Mathlib.Tactic.NormNum

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

def Weight (c : ℝ) (f : ℤ → ℝ) : Prop :=
  ∀ (E : Type) [Fintype E] (u : E → ℤ) (g : E → ℝ) (B : ℝ), 0 ≤ B →
    (∀ l r : ℤ, |∑ e, if u e ∈ Icc l r then g e else 0| ≤ B) →
    |∑ e, f (u e)*g e| ≤ c*B

variable {l r : ℤ} {n : ℕ}

theorem weight_ramp (l r : ℤ) (hn : 0 < n) : Weight 1 (ramp l r n) := by
  intro E _ u g B _ h
  simp only [ramp,div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),div_le_iff₀
    (Nat.cast_pos.mpr hn : (0:ℝ) < n),sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s := range n) (fun k _ => h (l-k) (r+k))).trans_eq ?_)
  simp [mul_comm]

private theorem weight_pair (l r s t : ℤ) :
    Weight 2 (fun x => (if x ∈ Icc l r then (1:ℝ) else 0) -
      (if x ∈ Icc s t then 1 else 0)) := by
  intro E _ u g B _ h
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h l r) (h s t))

theorem weight_diff (hl : l ≤ r) (hn : 0 < n) (d : ℤ) (hd : |d| ≤ 1) :
    Weight 2 (fun x => (n:ℝ)*(ramp l r n (x+d)-ramp l r n x)) := by
  rw [abs_le] at hd
  rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl | rfl | rfl
  · simp only [← sub_eq_add_neg,ramp_diff_sub hl hn]
    exact weight_pair _ _ _ _
  · intro E _ u g B hB _
    simpa using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hB
  · simp only [ramp_diff_add hl hn]
    exact weight_pair _ _ _ _

theorem weight_box {c d e : ℝ} {f g k : ℤ → ℝ}
    (hf : Weight c f) (hg : Weight d g) (hk : Weight e k)
    (_hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) {E : Type} [Fintype E]
    (x : E → Cell) (v : E → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (flat : ∀ l r, |∑ i, if x i ∈ box l r then v i else 0| ≤ B) :
    |∑ i, f (x i).1*g (x i).2.1*k (x i).2.2*v i| ≤ c*(d*(e*B)) := by
  simp only [mul_assoc]
  apply hf E (fun i => (x i).1) (fun i => g (x i).2.1*(k (x i).2.2*v i)) _
    (mul_nonneg hd (mul_nonneg he hB))
  intro a b
  have h := hg E (fun i => (x i).2.1)
    (fun i => if (x i).1 ∈ Icc a b then k (x i).2.2*v i else 0) _ (mul_nonneg he hB)
  simp only [mul_ite,mul_zero] at h
  apply h
  intro s t
  have q := hk E (fun i => (x i).2.2)
    (fun i => if (x i).2.1 ∈ Icc s t then if (x i).1 ∈ Icc a b then v i else 0 else 0) B hB
  simp only [mul_ite,mul_zero] at q
  apply q
  intro j m
  refine le_trans (le_of_eq (congrArg abs ?_)) (flat (a,s,j) (b,t,m))
  refine sum_congr rfl fun i _ => ?_
  simp only [box,mem_product]
  split_ifs <;> first | rfl | tauto

end DiamondDimerizationEntropy.Grid3
