module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridRepeatBound.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem repeat_bound (q : Cell → ℝ) {p : ℕ} (hp : 0 < p) (b : ∀ x, |q x| ≤ 1)
    (sum : ∀ x, (∑ j ∈ range p, q (x+j • e2)) = 0) (x : Cell) (d : ℕ) :
    |(∑ y ∈ cube 0 d, q (x+y)) / ((2*(d:ℝ)+1)^3)| ≤ p / (2*(d:ℝ)+1) := by
  have segment (n : ℕ) (z : Cell) : |∑ j ∈ range n, q (z+j • e2)| ≤ p := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < p
      · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => b (z+j • e2)).trans ?_)
        simpa using (Nat.cast_le.mpr hn.le : (n:ℝ) ≤ p)
      · have eq : n = (n-p)+p := by omega
        have tail : (∑ j ∈ range p, q (z+((n-p)+j) • e2)) = 0 := by
          simpa only [add_nsmul,add_assoc] using sum (z+(n-p) • e2)
        rw [eq,sum_range_add,tail,add_zero]
        exact ih (n-p) (by omega)
  let A := Icc (-(d:ℤ)) (d:ℤ)
  have size : (A.card : ℝ) = 2*d+1 := by
    have e : A.card = 2*d+1 := by unfold A; rw [Int.card_Icc]; omega
    rw [e]
    push_cast
    rfl
  have line (a c : ℤ) : |∑ j ∈ A, q (x+(a,j,c))| ≤ p := by
    refine le_trans (le_of_eq (congrArg abs ?_)) (segment (2*d+1) (x+(a,-(d:ℤ),c)))
    apply sum_bij' (fun (j : ℤ) _ => (j+d).toNat) (fun (i : ℕ) _ => (i:ℤ)-d)
    · intro j hj; simp only [A,mem_Icc,mem_range] at hj ⊢; omega
    · intro i hi; simp only [A,mem_Icc,mem_range] at hi ⊢; omega
    · intro j hj; simp only [A,mem_Icc] at hj; omega
    · intro i _; omega
    · intro j hj
      simp only [A,mem_Icc] at hj
      rw [add_assoc]
      congr 2
      ext <;> simp [e2]
      omega
  have bound : |∑ y ∈ cube 0 d, q (x+y)| ≤ (2*(d:ℝ)+1)*((2*(d:ℝ)+1)*p) := by
    rw [show cube 0 d = A ×ˢ A ×ˢ A by simp [cube,box,A],sum_product]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ => (2*(d:ℝ)+1)*p) fun a _ => ?_).trans_eq ?_)
    · rw [sum_product,sum_comm]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => line a c).trans_eq ?_)
      rw [sum_const,nsmul_eq_mul,size]
    · rw [sum_const,nsmul_eq_mul,size]
  rw [abs_div,abs_of_pos (by positivity : 0 < (2*(d:ℝ)+1)^3),div_le_iff₀ (by positivity)]
  refine bound.trans_eq ?_
  field_simp

end DiamondDimerizationEntropy.Grid3
