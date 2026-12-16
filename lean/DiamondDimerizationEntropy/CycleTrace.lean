module

/- Adapted from ice-residual-entropy/lean/IceEntropy/CycleTrace.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Cycle sums for powers of a matrix and powers of a pair.
The starting site is distinguished, so no orbit-size factor occurs. -/

@[expose] public section
namespace DiamondDimerizationEntropy.CycleTrace
open Finset Matrix
noncomputable section

variable {n : Type*}

def splitPairs (I n : Type*) : ((I × Bool) → n) ≃ (I → n) × (I → n) where
  toFun x := (fun i => x (i,false), fun i => x (i,true))
  invFun p := fun (i,b) => if b then p.2 i else p.1 i
  left_inv x := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv p := by rfl

def pathWeight (M : Matrix n n ℝ) {r : ℕ} (i j : n) (u : Fin r → n) :=
  let x : Fin (r+1) → n := Fin.cons i u
  (∏ k : Fin r, M (x k.castSucc) (u k)) * M (x (Fin.last r)) j

theorem path_cons (M : Matrix n n ℝ) {r : ℕ} (i j k : n) (u : Fin r → n) :
    pathWeight M i j (Fin.cons k u : Fin (r+1) → n) = M i k * pathWeight M k j u := by
  have hv (l : Fin (r+1)) :
      (Fin.cons i (Fin.cons k u) : Fin (r+2) → n) l.succ =
        (Fin.cons k u : Fin (r+1) → n) l := by simp
  unfold pathWeight
  dsimp only
  rw [Fin.prod_univ_succ, mul_assoc]
  simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, hv, Fin.cons_succ,
    ← Fin.succ_last]

variable [Fintype n] [DecidableEq n]

theorem pow_apply (M : Matrix n n ℝ) (r : ℕ) (i j : n) :
    (M ^ (r+1)) i j = ∑ u : Fin r → n, pathWeight M i j u := by
  induction r generalizing i with
  | zero => simp [pathWeight, Fin.last_zero]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    let e := Fin.consEquiv (n := r) (fun _ => n)
    rw [← Equiv.sum_comp e (pathWeight M i j), Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [ih, mul_sum]
    exact sum_congr rfl fun u _ => (path_cons M i j k u).symm

theorem trace_pow (M : Matrix n n ℝ) (r : ℕ) :
    Matrix.trace (M ^ (r+1)) =
      ∑ x : Fin (r+1) → n, ∏ i, M (x i) (x (finRotate (r+1) i)) := by
  let e := Fin.consEquiv (n := r) (fun _ => n)
  rw [Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change (M ^ (r+1)) i i = _
  rw [pow_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_castSucc, finRotate_last]
  have rot (k : Fin r) : finRotate (r+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
  simp only [e, Fin.consEquiv_apply, pathWeight, rot, Fin.cons_succ, Fin.cons_zero]

theorem trace_mul_pow (M N : Matrix n n ℝ) (r : ℕ) :
    Matrix.trace ((M*N) ^ (r+1)) =
      ∑ x : Fin (r+1) × Bool → n, ∏ i : Fin (r+1),
        M (x (i,false)) (x (i,true)) * N (x (i,true)) (x (finRotate (r+1) i,false)) := by
  rw [trace_pow, ← (splitPairs (Fin (r+1)) n).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rfl

end
end DiamondDimerizationEntropy.CycleTrace
