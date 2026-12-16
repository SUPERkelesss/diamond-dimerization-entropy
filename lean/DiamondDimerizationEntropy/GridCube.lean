module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridCube.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBoundary
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

def box (l r : Cell) : Finset Cell :=
  Icc l.1 r.1 ×ˢ Icc l.2.1 r.2.1 ×ˢ Icc l.2.2 r.2.2

def cube (x : Cell) (n : ℕ) : Finset Cell :=
  box (x.1-n,x.2.1-n,x.2.2-n) (x.1+n,x.2.1+n,x.2.2+n)

theorem mem_cube (x y : Cell) (n : ℕ) :
    y ∈ cube x n ↔ |y.1-x.1| ≤ n ∧ |y.2.1-x.2.1| ≤ n ∧ |y.2.2-x.2.2| ≤ n := by
  simp only [cube,box,mem_product,mem_Icc,abs_le]
  omega

theorem card_cube (x : Cell) (n : ℕ) : (cube x n).card = (2*n+1)^3 := by
  have side_card (u : ℤ) : (Icc (u-n) (u+n)).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  simp only [cube,box,card_product,side_card,pow_succ,pow_zero,one_mul,Nat.mul_assoc]

theorem cube_mono (x : Cell) : Monotone (cube x) := by
  intro n m h y hy
  rw [mem_cube] at hy ⊢
  have le : (n : ℤ) ≤ m := by omega
  exact ⟨hy.1.trans le,hy.2.1.trans le,hy.2.2.trans le⟩

theorem cube_ball {x y z : Cell} {n m : ℕ} (hy : y ∈ cube x n) (hz : z ∈ cube y m) :
    z ∈ cube x (n+m) := by
  simp only [mem_cube,abs_le] at hy hz ⊢
  omega

theorem cube_step {x y z : Cell} {n : ℕ} (hy : y ∈ cube x n) (hz : z ∈ cube y 1) :
    z ∈ cube x (n+1) :=
  cube_ball hy hz

theorem symm_mem_cube {x y : Cell} {n : ℕ} (hy : y ∈ cube x n) : x ∈ cube y n := by
  simp only [mem_cube,abs_le] at hy ⊢
  omega

theorem mem_cube_comm {x y : Cell} {n : ℕ} : y ∈ cube x n ↔ x ∈ cube y n :=
  ⟨symm_mem_cube,symm_mem_cube⟩

end DiamondDimerizationEntropy.Grid3
