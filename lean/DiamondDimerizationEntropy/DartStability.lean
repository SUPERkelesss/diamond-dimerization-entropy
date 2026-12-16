module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartStability.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DartEnergy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.Trail
open Finset

variable {α : Type}

private theorem square_avg (T : Equiv.Perm α) (u : α → ℝ) {n : ℕ} (hn : 0 < n) (x : α) :
    (avg T u n x)^2 ≤ avg T (fun y => (u y)^2) n x := by
  let a := avg T u n x
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have eq : (∑ i ∈ range n, u ((T^i) x)) = a*n := (div_eq_iff hp.ne').mp rfl
  have le : (∑ i ∈ range n, (2*a*u ((T^i) x)-a^2)) ≤
      ∑ i ∈ range n, (u ((T^i) x))^2 :=
    sum_le_sum fun i _ => by linarith only [sq_nonneg (u ((T^i) x)-a)]
  rw [sum_sub_distrib,← mul_sum,eq,sum_const,card_range,nsmul_eq_mul] at le
  change a^2 ≤ (∑ i ∈ range n, (u ((T^i) x))^2) / n
  rw [le_div_iff₀ hp]
  linarith only [le]

theorem stability (T : Equiv.Perm α) (S : Finset α) (h : ∀ x ∈ S, T x ∈ S)
    (u : α → ℝ) (n : ℕ) :
    (∑ x ∈ S, (smooth T u n ((T^n) x) - smooth T u n x)^2) ≤
      4*((∑ x ∈ S, (avg T u n x)^2) - ∑ x ∈ S, (avg T u (2*n) x)^2) := by
  rw [← drop T S h u n]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  let v := fun y => avg T u n ((T^n) y) - avg T u n y
  have eq (x : α) : smooth T u n ((T^n) x) - smooth T u n x = avg T⁻¹ v n x := by
    unfold smooth avg
    rw [← sub_div,← sum_sub_distrib]
    apply congrArg (· / (n:ℝ))
    refine sum_congr rfl fun i _ => ?_
    have comm : (T⁻¹ ^ i) ((T^n) x) = (T^n) ((T⁻¹ ^ i) x) :=
      DFunLike.congr_fun ((Commute.refl T).inv_left.pow_pow i n).eq x
    rw [comm]
    rfl
  simp only [eq]
  refine (sum_le_sum fun x _ => square_avg T⁻¹ v hn x).trans_eq ?_
  have one (x : α) : avg T (fun _ => 1) n x = 1 := by
    simp [avg,(Nat.cast_pos.mpr hn : (0:ℝ) < n).ne']
  simpa only [one,one_mul] using adjoint T S h (fun _ => 1) (fun x => (v x)^2) n

end DiamondDimerizationEntropy.Trail
