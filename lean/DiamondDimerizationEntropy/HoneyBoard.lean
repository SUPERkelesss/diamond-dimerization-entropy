module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyBoard.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyLine
public import DiamondDimerizationEntropy.HoneyPaths
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Board (n : ℕ) := (Fin (n+1) → Mask n) × (Fin n → Move n)

def Valid (W : Board n) := ∀ y : Fin n, legal (W.1 y.succ) (W.1 y.castSucc) (W.2 y)

instance (W : Board n) : Decidable (Valid W) := by
  unfold Valid
  infer_instance

def cost (a b : ℝ) (W : Board n) := ∏ y : Fin n, weight a b (W.1 y.succ) (W.2 y).2

def fullSum (n : ℕ) [NeZero n] (a b : ℝ) := ∑ S, ∑ T, (row (n:=n) a b ^ n) S T

theorem board_sum (n : ℕ) [NeZero n] (a b : ℝ) :
    (∑ W : {W : Board n // Valid W}, cost a b W.val) = fullSum n a b := by
  let f := fun W : Board n => ∏ y : Fin n,
    if legal (W.1 y.succ) (W.1 y.castSucc) (W.2 y)
    then weight a b (W.1 y.succ) (W.2 y).2 else 0
  trans ∑ W : Board n, f W
  · rw [← Fintype.sum_subset (s := {W : Board n | Valid W}) (f := f),sum_subtype (univ.filter Valid) (by simp : ∀ W : Board n, W ∈ univ.filter Valid ↔ Valid W)]
    · unfold cost f
      refine sum_congr rfl fun W _ => prod_congr rfl fun y _ => ?_
      exact (ite_eq_left (W.property y)).symm
    · intro W hw
      simp only [mem_filter,mem_univ,true_and]
      by_contra no
      apply hw
      unfold f
      obtain ⟨y,hy⟩ := not_forall.mp no
      exact prod_eq_zero (mem_univ y) (ite_eq_right hy)
  rw [fullSum,← path_total,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp only [row,Matrix.of_apply,Fintype.prod_sum]
  rfl

end
end DiamondDimerizationEntropy.Honey
