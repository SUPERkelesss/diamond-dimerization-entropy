module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TorusCount.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.CycleTrace
public import DiamondDimerizationEntropy.Layers
public import DiamondDimerizationEntropy.NetworkCount

/-! Exact matching counts from transfer traces on finite tori. -/

@[expose] public section
namespace DiamondDimerizationEntropy.TorusCount
open Finset FourierVertex ColorVertex Layers ClosedIce TracePaths
noncomputable section

theorem count_pos {N : Type*} [Fintype N] [DecidableEq N] (e : Routing N) :
    0 < (network e).count := ClosedIce.count_pos e

def pairNext (r : ℕ) : Equiv.Perm (Fin (r+1) × Bool) where
  toFun p := if p.2 then (finRotate (r+1) p.1,false) else (p.1,true)
  invFun p := if p.2 then (p.1,false) else ((finRotate (r+1)).symm p.1,true)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

variable {Q : Type*} (d : Offsets Q)

def cubic (r : ℕ) := route (finRotate (r+1)) (fun _ => d)
def hexagonal (r : ℕ) := route (pairNext r) (fun p => if p.2 then reverse d else d)

variable [Fintype Q] [DecidableEq Q]

def matrix := transfer (localWeight ice d)

theorem cubic_trace (r : ℕ) :
    Matrix.trace (matrix d ^ (r+1)) =
      ((network (cubic d r)).count : ℝ) := by
  have h : Matrix.trace (matrix d ^ (r+1)) = partition (cubic d r) ice := by
    rw [CycleTrace.trace_pow,cubic,Layers.contraction]
    rfl
  rw [h,partition_ice_eq_count]

theorem hexagonal_trace (r : ℕ) :
    Matrix.trace ((matrix d * (matrix d).transpose) ^ (r+1)) =
      ((network (hexagonal d r)).count : ℝ) := by
  have h : Matrix.trace ((matrix d * (matrix d).transpose) ^ (r+1)) =
      partition (hexagonal d r) ice := by
    rw [CycleTrace.trace_mul_pow,hexagonal,Layers.contraction]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [show (univ : Finset Bool) = {false,true} by decide, prod_insert (by decide), prod_singleton]
    simp only [pairNext, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false, ite_true, reversed, matrix]
  rw [h,partition_ice_eq_count]

theorem cubic_pos (r : ℕ) : 0 < (network (cubic d r)).count := count_pos _
theorem hexagonal_pos (r : ℕ) : 0 < (network (hexagonal d r)).count := count_pos _

end
end DiamondDimerizationEntropy.TorusCount
