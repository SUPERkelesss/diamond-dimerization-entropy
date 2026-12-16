module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridStripe.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridLaw
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3
noncomputable section

def phase (a : Fin 4 → ℝ) (x : Cell) : ℝ :=
  (x.1:ℝ)*(a 0+a 1) + (x.2.1:ℝ)*a 1 + (x.2.2:ℝ)*a 1

def «prefix» (a : Fin 4 → ℝ) : Fin 4 → ℝ := ![0,a 0,a 0+a 1,a 0+a 1+a 2]

def stripe (a : Fin 4 → ℝ) (e : Wire) : ℝ :=
  (⌊phase a e.1 + «prefix» a e.2 + a e.2⌋ : ℤ) -
    (⌊phase a e.1 + «prefix» a e.2⌋ : ℤ)

theorem stripe_binary (a : Fin 4 → ℝ) (b : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (e : Wire) :
    stripe a e = 0 ∨ stripe a e = 1 := by
  let z := phase a e.1 + «prefix» a e.2
  have lo := Int.floor_mono (le_add_of_nonneg_right (a := z) (b e.2).1)
  have hi := Int.floor_mono (add_le_add_right (b e.2).2 z)
  rw [Int.floor_add_one] at hi
  have eq : ⌊z+a e.2⌋ = ⌊z⌋ ∨ ⌊z+a e.2⌋ = ⌊z⌋+1 := by omega
  unfold stripe
  unfold z at eq
  rcases eq with h|h <;> simp [h]

private theorem one (x : ℝ) : (⌊x+1⌋ : ℝ) - (⌊x⌋ : ℝ) = 1 := by
  rw [Int.floor_add_one]
  push_cast
  ring

theorem stripe_law (a : Fin 4 → ℝ) (sum : ∑ i, a i = 1) (D : Finset Cell) :
    Law (fun _ => true) D 1 (stripe a) := by
  intro x _
  rw [Fin.sum_univ_four] at sum
  have last (z : ℝ) : (⌊z+a 0+a 1+a 2+a 3⌋ : ℝ) - (⌊z⌋ : ℝ) = 1 := by
    rw [show z+a 0+a 1+a 2+a 3 = z+1 by linarith only [sum]]
    exact one z
  constructor
  · rw [Fin.sum_univ_four]
    simp [stripe,«prefix»]
    have h := last (phase a x)
    ring_nf at h ⊢
    exact h
  · rw [Fin.sum_univ_four]
    have h := last (phase a x - a 1)
    simp [stripe,«prefix»,phase,src,off,e1,e2,e3] at h ⊢
    ring_nf at h ⊢
    exact h

end
end DiamondDimerizationEntropy.GridIce
