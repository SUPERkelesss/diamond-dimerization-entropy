module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairTilt.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairGibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

theorem energy_shift (D : Finset Cell) {f h : Tilt} {ε : ℝ}
    (near : ∀ i, |f i-h i| ≤ ε) (X : Bits) :
    |energy D f X - energy D h X| ≤ 4*ε*D.card := by
  have pos := (abs_nonneg _).trans (near 0)
  have term (x : Cell) (i : Fin 4) :
      |f i * flow X (x,i) - h i * flow X (x,i)| ≤ ε := by
    rw [← sub_mul,flow]
    cases X (x,i) <;> simp [pos,near]
  unfold energy
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g := fun _ => 4*ε) fun x _ => ?_).trans_eq ?_)
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => term x i).trans_eq ?_)
    simp
  · rw [sum_const,nsmul_eq_mul,mul_comm]

theorem dominates (σ : Stack) (D : Finset Cell) {f g h : Tilt} {ε : ℝ}
    (nf : ∀ i, |f i-h i| ≤ ε) (ng : ∀ i, |g i-h i| ≤ ε) (z : Twins σ D) :
    pairLaw σ D f g z * (∑ y : Twins σ D, joint D h h y.val) ≤
      Real.exp (16*ε*D.card) * joint D h h z.val := by
  rw [pairLaw,div_mul_eq_mul_div,div_le_iff₀ (ratio_pos σ D f g),← sum_joint,mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [joint,← Real.exp_add,Real.exp_le_exp]
  linarith only [(abs_le.mp (energy_shift D nf z.val.x)).2,
    (abs_le.mp (energy_shift D ng z.val.y)).2,
    (abs_le.mp (energy_shift D nf y.val.x)).1,
    (abs_le.mp (energy_shift D ng y.val.y)).1]

end DiamondDimerizationEntropy.PairGraph
