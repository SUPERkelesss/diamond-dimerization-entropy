module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridMask.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCharge
public import DiamondDimerizationEntropy.GridSplice

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall

theorem mask_flat (σ : Stack) (D : Finset Cell) {l r : Cell} {m : ℕ}
    (sub : pad l r m ⊆ D) {q : Wire → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (bound : ∀ e ∈ edges σ D, |q e| ≤ c) (S : Finset (Vertex D))
    (test : ∀ i : Tag, ∀ u w : Cell, |∑ x ∈ chosen D l r m S ∩ box u w,
      if σ x.2.2 = i.1 then q (x,i.2) else 0| ≤ B) :
    Discrepancy σ D (mask (tail σ D) (head σ D) (block D l r 0) (block D l r m)
      (restrictFlow σ D q)) S
      (B + (((border (tail σ D) (head σ D) S ∩ between (tail σ D)
        (block D l r 0) (block D l r m)).card : ℝ) +
        (border (tail σ D) (head σ D) (block D l r 0)).card +
        (border (tail σ D) (head σ D) (block D l r m)).card)*c) := by
  intro i u w
  let weight := fun e : Bond σ D => if tag σ D e = i ∧ e.val.1 ∈ box u w then (1:ℝ) else 0
  have b (e : Bond σ D) : |restrictFlow σ D q e * weight e| ≤ c := by
    unfold weight
    split
    · rw [mul_one]
      exact bound _ e.property
    · rwa [mul_zero, abs_zero]
  have err := mask_error (tail σ D) (head σ D) (block D l r 0) (block D l r m) S
    (restrictFlow σ D q) weight b
  unfold weight at err
  rw [charge_sum σ D sub S q i u w] at err
  refine le_trans (le_of_eq ?_) (err.trans (add_le_add_left (test i u w) _))
  apply congrArg abs
  refine sum_congr rfl fun e _ => ?_
  by_cases a : tag σ D e = i <;> by_cases d : e.val.1 ∈ box u w <;> simp [part,a,d]

end DiamondDimerizationEntropy.GridIce
