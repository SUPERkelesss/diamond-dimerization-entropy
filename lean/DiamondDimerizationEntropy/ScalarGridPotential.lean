module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridPotential.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridNodes

/-! Construct the potential on the universal cover. A cyclic primitive supplies the mean-zero part, and the affine term carries the period increment. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

def origin (J : Flow (ZMod N)) (B : ℝ) (x : ZMod N) :=
  tube N 1 (fun y => J.b 0 y-B) (x-1)

def height (t : ℕ) (J : Flow (ZMod N)) (B : ℝ) (x : ℤ) (k : ℕ) :=
  (x*B + origin J B x - origin J B 0 -
    ∑ i ∈ range (min k t), J.j i (x-1))/N

theorem height_zero (t : ℕ) (J : Flow (ZMod N)) (B : ℝ) : height t J B 0 0 = 0 := by
  simp [height]

theorem height_period (t : ℕ) (J : Flow (ZMod N)) (B : ℝ) (x : ℤ) (k : ℕ) :
    height t J B (x+N) k = height t J B x k+B := by
  simp only [height,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero]
  have := res_pos N
  field_simp
  ring

theorem origin_step (v : Valid a b B t J) (x : ZMod N) :
    origin J B (x+1) - origin J B x = J.b 0 x - B := by
  have e := tube_diff N 1 (fun y => J.b 0 y-B) x
  rw [Fast.orbit,expect_sub_distrib,Fintype.expect_const,v.mass,sub_self,sub_zero] at e
  rw [origin,origin,add_sub_cancel_right]
  exact e

theorem height_up (t : ℕ) (J : Flow (ZMod N)) (B : ℝ) (x : ℤ) (hk : k < t) :
    height t J B x k - height t J B x (k+1) = J.j k (x-1)/N := by
  rw [height,height,min_eq_left hk.le,min_eq_left (show k+1 ≤ t from hk),sum_range_succ]
  ring

theorem height_end (J : Flow (ZMod N)) (B : ℝ) (x : ℤ) (h : t ≤ k) :
    height t J B x k = height t J B x t := by simp [height,min_eq_right h]

theorem Valid.dx (v : Valid a b B t J) (x : ℤ) (h : k ≤ t) :
    height t J B (x+1) k - height t J B x k = J.b k x/N := by
  induction k with
  | zero =>
    simp only [height,zero_min,range_zero,sum_empty,sub_zero,Int.cast_add,Int.cast_one]
    rw [← sub_div]
    congr 1
    linarith only [origin_step v x]
  | succ k ih =>
    have y := v.div k h x
    simp only [diff,sub_zero,sub_self,add_zero,one_mul] at y
    have e := height_up _ J B (x+1) h
    rw [Int.cast_add,Int.cast_one,add_sub_cancel_right] at e
    have g := ih (Nat.le_of_succ_le h)
    rw [y,add_div,sub_div] at g
    linarith only [e,height_up _ J B x h,g]

end
end DiamondDimerizationEntropy.ScalarGrid
