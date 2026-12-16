module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairActivity.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairGibbs
public import DiamondDimerizationEntropy.PairReplace
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section

def fee (h : Tilt) (m : ℕ) := Real.exp (((2*(m:ℝ)+1)^3) * (∑ i, 2*|h i|))

theorem fee_pos (h : Tilt) (m : ℕ) : 0 < fee h m := Real.exp_pos _

private theorem energy_level (D : Finset Cell) (h : Tilt) (z : Pair) :
    energy D h z.x + energy D h z.y = ∑ x ∈ D, ∑ i, h i * load z.level (x,i) := by
  simp only [energy,level_load,Pi.add_apply,mul_add,sum_add_distrib]

theorem same_far_activity (D : Finset Cell) (h : Tilt) {m : ℕ} {o : Cell} {z w : Pair}
    (s : SameFar o m z w) : joint D h h z ≤ fee h m * joint D h h w := by
  have bound (q : Double) (e : Wire) : 0 ≤ load q e ∧ load q e ≤ 2 := by
    unfold load
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show (q e).val ≤ 2 by omega)⟩
  let diff := fun x : Cell => ∑ i, h i * (load z.level (x,i) - load w.level (x,i))
  have eq : (∑ x ∈ D ∩ cube o m, diff x) = ∑ x ∈ D, diff x := by
    apply sum_subset inter_subset_left
    intro x hx ho
    have far := fun i : Fin 4 => s.1 (x,i) (fun h => ho (mem_inter.mpr ⟨hx,h⟩))
    simp [diff,load,far]
  unfold joint fee
  rw [← Real.exp_add,Real.exp_le_exp,sub_le_iff_le_add.symm,energy_level,energy_level]
  simp only [← sum_sub_distrib, ← mul_sub]
  change (∑ x ∈ D, diff x) ≤ _
  rw [← eq]
  calc
    _ ≤ ∑ _x ∈ D ∩ cube o m, ∑ i, 2*|h i| := by
      refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
      have le : |load z.level (x,i) - load w.level (x,i)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [bound z.level (x,i),bound w.level (x,i)]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right le (abs_nonneg _)
    _ ≤ ∑ _x ∈ cube o m, ∑ i, 2*|h i| :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_cube]; push_cast; rfl

end
end DiamondDimerizationEntropy.PairGraph
