module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartKernel.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DartMean
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace DiamondDimerizationEntropy.Trail
open Finset
noncomputable section
variable {α : Type} (T : Equiv.Perm α) (u : α → ℝ)

def blur (n : ℕ) := avg T⁻¹ (avg T u n) n

theorem blur_bound (b : ∀ x, |u x| ≤ 1) (n : ℕ) (x : α) : |blur T u n x| ≤ 1 :=
  avg_bound T⁻¹ _ (avg_bound T u b n) n x

theorem blur_next (b : ∀ x, |u x| ≤ 1) {n : ℕ} (hn : 0 < n) (x : α) :
    |blur T u n (T x) - blur T u n x| ≤ 2/(n:ℝ) := by
  rw [abs_sub_comm]
  simpa [blur] using avg_next T⁻¹ _ (avg_bound T u b n) hn (T x)

private theorem reverse_iter (r : α → α) (ht : ∀ x, T (r (T x)) = r x)
    (n : ℕ) (x : α) : (T^n) (r x) = r ((T⁻¹^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    simpa using ht (T⁻¹ ((T⁻¹^n) x))

theorem blur_rev (r : α → α) (ht : ∀ x, T (r (T x)) = r x)
    (hu : ∀ x, u (r x) = -u x) (n : ℕ) (x : α) :
    blur T u n (r x) = -blur T u n x := by
  have hi (y : α) : T⁻¹ (r (T⁻¹ y)) = r y := by
    apply T.injective
    simpa using (ht (T⁻¹ y)).symm
  have flip (i j : ℕ) :
      u ((T^j) ((T⁻¹^i) (r x))) = -u ((T^i) ((T⁻¹^j) x)) := by
    rw [reverse_iter T⁻¹ r hi,inv_inv,reverse_iter T r ht,hu]
    have comm : Commute T⁻¹ T := by simp [Commute,SemiconjBy]
    rw [← Equiv.Perm.mul_apply,(comm.pow_pow j i).eq,Equiv.Perm.mul_apply]
  simp only [blur,avg,flip,sum_neg_distrib,neg_div]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

end
end DiamondDimerizationEntropy.Trail
