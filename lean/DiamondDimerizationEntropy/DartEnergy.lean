module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartEnergy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DartMean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Trail
open Finset
noncomputable section
variable {α : Type} (T : Equiv.Perm α)

def smooth (u : α → ℝ) (n : ℕ) := avg T⁻¹ (avg T u n) n

variable (S : Finset α) (h : ∀ x ∈ S, T x ∈ S)
include h

private theorem shift_sum (f : α → ℝ) (n : ℕ) :
    ∑ x ∈ S, f ((T^n) x) = ∑ x ∈ S, f x := by
  classical
  have closed (x : α) (hx : x ∈ S) : (T^n) x ∈ S := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ']; exact h _ ih
  have inj : Set.InjOn (T^n) S := (T^n).injective.injOn
  have eq : S.image (T^n) = S := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injOn inj).ge
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact closed x hx
  exact (sum_image (f := f) inj).symm.trans (congrArg (fun A => ∑ x ∈ A, f x) eq)

theorem adjoint (u v : α → ℝ) (n : ℕ) :
    (∑ x ∈ S, u x * avg T⁻¹ v n x) = ∑ x ∈ S, avg T u n x * v x := by
  simp only [avg,← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul]
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← sum_mul,sum_comm,sum_comm (s := S)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← shift_sum T S h (fun x => u x * v ((T⁻¹ ^ i) x)) i]
  simp [inv_pow]

theorem intensity (u : α → ℝ) (n : ℕ) :
    (∑ x ∈ S, u x * smooth T u n x) = ∑ x ∈ S, (avg T u n x)^2 := by
  simp only [smooth,adjoint T S h,pow_two]

theorem drop (u : α → ℝ) (n : ℕ) :
    (∑ x ∈ S, (avg T u n ((T^n) x) - avg T u n x)^2) =
    4*((∑ x ∈ S, (avg T u n x)^2) - ∑ x ∈ S, (avg T u (2*n) x)^2) := by
  have eq (x : α) : (avg T u n ((T^n) x) - avg T u n x)^2 =
      2*(avg T u n ((T^n) x))^2 + 2*(avg T u n x)^2 - 4*(avg T u (2*n) x)^2 := by
    rw [avg_double]
    ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [shift_sum T S h (fun x => (avg T u n x)^2) n]
  ring

end
end DiamondDimerizationEntropy.Trail
