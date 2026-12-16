module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TracePaths.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-! Finite labelled path expansion, including zero steps and signed weights. -/

@[expose] public section

namespace DiamondDimerizationEntropy.TracePaths

open Finset Matrix

noncomputable section

abbrev Path (n α : Type*) (r : ℕ) := n × (Fin r → n × α)

variable {n α : Type*} {r : ℕ}

def vertex (p : Path n α r) : Fin (r + 1) → n :=
  Fin.cons p.1 (fun i => (p.2 i).1)

def src (p : Path n α r) (i : Fin r) : n := vertex p i.castSucc

def dst (p : Path n α r) (i : Fin r) : n := (p.2 i).1

def label (p : Path n α r) (i : Fin r) : α := (p.2 i).2

def endpoint (p : Path n α r) : n := vertex p (Fin.last r)

variable (K : n → n → α → ℝ)

def transfer [Fintype α] : Matrix n n ℝ := Matrix.of fun i j => ∑ a, K i j a

variable [DecidableEq n]

def weightTo (p : Path n α r) (j : n) : ℝ :=
  (if endpoint p = j then 1 else 0) * ∏ i, K (src p i) (dst p i) (label p i)

def weight (p : Path n α r) : ℝ :=
  (if endpoint p = p.1 then 1 else 0) * ∏ i, K (src p i) (dst p i) (label p i)

theorem weightTo_cons (i j k : n) (a : α) (u : Fin r → n × α) :
    weightTo K ((i, Fin.cons (k,a) u) : Path n α (r+1)) j =
      K i k a * weightTo K (k,u) j := by
  have hv (l : Fin (r + 1)) :
      vertex ((i, Fin.cons (k,a) u) : Path n α (r+1)) l.succ = vertex (k,u) l := by
    cases l using Fin.cases <;> simp [vertex]
  unfold weightTo
  rw [Fin.prod_univ_succ]
  have hend : endpoint ((i, Fin.cons (k,a) u) : Path n α (r+1)) = endpoint (k,u) :=
    hv (Fin.last r)
  rw [hend, mul_left_comm]
  congr 1
  congr 1
  apply prod_congr rfl
  intro l _
  simp only [src, dst, label, ← Fin.succ_castSucc, hv, Fin.cons_succ]

variable [Fintype n] [Fintype α]

theorem pow_apply (r : ℕ) (i j : n) :
    (transfer K ^ r) i j = ∑ u : Fin r → n × α, weightTo K (i,u) j := by
  induction r generalizing i with
  | zero => simp [Matrix.one_apply, weightTo, endpoint, vertex, Fin.last_zero]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    let e := Fin.consEquiv (n := r) (fun _ => n × α)
    rw [← Equiv.sum_comp e (fun u => weightTo K (i,u) j), Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    rw [ih]
    rw [transfer, Matrix.of_apply, sum_mul]
    simp only [mul_sum, e, Fin.consEquiv_apply,
      weightTo_cons]

theorem trace_pow (r : ℕ) :
    Matrix.trace (transfer K ^ r) = ∑ p : Path n α r, weight K p := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => pow_apply K r i i

end
end DiamondDimerizationEntropy.TracePaths
