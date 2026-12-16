module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyMatrix.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Honey
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem power_lower (M : Matrix ι ι ℝ) (A : Matrix ι ι ℂ)
    (dom : ∀ i j, ‖A i j‖ ≤ M i j) {z : ℂ} {x : ι → ℂ}
    (ne : x ≠ 0) (eig : A.mulVec x = z • x) (n : ℕ) :
    ‖z‖^n ≤ ∑ i, ∑ j, (M^n) i j := by
  have entry (m : ℕ) (i j : ι) : ‖(A^m) i j‖ ≤ (M^m) i j := by
    induction m generalizing i with
    | zero =>
      simp only [pow_zero,Matrix.one_apply]
      split <;> simp
    | succ m ih =>
      rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (dom i k) (ih k) (norm_nonneg _) ((norm_nonneg _).trans (dom i k))
  have ev : (A^n).mulVec x = z^n • x := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,← mulVec_mulVec,eig,mulVec_smul,ih,smul_smul,pow_succ']
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => ‖x j‖) ⟨u,mem_univ _⟩
  have pos : 0 < ‖x i‖ := (norm_pos_iff.mpr hu).trans_le (hi u (mem_univ _))
  apply le_of_mul_le_mul_right _ pos
  rw [← norm_pow,← norm_smul,← Pi.smul_apply,← ev]
  calc
    _ ≤ ∑ j, ‖(A^n) i j * x j‖ := norm_sum_le _ _
    _ ≤ (∑ j, (M^n) i j) * ‖x i‖ := by
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul]
      exact mul_le_mul (entry n i j) (hi j hj) (norm_nonneg _)
        ((norm_nonneg _).trans (entry n i j))
    _ ≤ _ := mul_le_mul_of_nonneg_right (single_le_sum
      (fun k _ => sum_nonneg fun j _ => (norm_nonneg _).trans (entry n k j))
      (mem_univ i)) pos.le

theorem power_upper (M : Matrix ι ι ℝ) {R : ℝ} (hr : 0 ≤ R)
    (bound : ∀ x : ι → ℝ, ∑ i, (M.mulVec x i)^2 ≤ R^2 * ∑ i, (x i)^2) (n : ℕ) :
    (∑ i, ∑ j, (M^n) i j) ≤ (Fintype.card ι : ℝ) * R^n := by
  have iter : ∑ i, ((M^n).mulVec (fun _ => 1) i)^2 ≤
      (R^n)^2 * (Fintype.card ι : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,pow_succ' R m,mul_pow,mul_assoc]
      exact (bound _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun _ => (1:ℝ)) ((M^n).mulVec (fun _ => 1))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  have e := cs.trans (mul_le_mul_of_nonneg_left iter (Nat.cast_nonneg _))
  simp only [mulVec,dotProduct,mul_one] at e
  apply le_of_sq_le_sq _ (by positivity)
  exact e.trans_eq (by ring)

end DiamondDimerizationEntropy.Honey
