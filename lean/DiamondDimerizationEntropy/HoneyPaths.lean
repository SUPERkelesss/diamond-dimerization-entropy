module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyPaths.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)

private noncomputable def pathWeight {n : ℕ} (s : Fin (n+1) → ι) :=
  ∏ i : Fin n, M (s i.succ) (s i.castSucc)

private theorem path_col (n : ℕ) (b : ι) :
    (∑ s : Fin n → ι, pathWeight M (Fin.cons b s)) = ∑ a, (M^n) a b := by
  induction n generalizing b with
  | zero => simp [pathWeight, Matrix.one_apply]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => ι)
    rw [← Equiv.sum_comp e (fun s => pathWeight M (Fin.cons b s)), Fintype.sum_prod_type,
      pow_succ]
    simp only [Matrix.mul_apply]
    rw [sum_comm (f := fun a c => (M^n) a c * M c b)]
    apply sum_congr rfl
    intro c _
    rw [← sum_mul, ← ih, sum_mul]
    apply sum_congr rfl
    intro s _
    simp only [e, Fin.consEquiv_apply, pathWeight, Fin.prod_univ_succ,
      ← Fin.succ_castSucc, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
    exact mul_comm _ _

theorem path_total (n : ℕ) :
    (∑ s : Fin (n+1) → ι, ∏ i : Fin n, M (s i.succ) (s i.castSucc)) =
      ∑ a, ∑ b, (M^n) a b := by
  let e := Fin.consEquiv (n := n) (fun _ => ι)
  change (∑ s : Fin (n+1) → ι, pathWeight M s) = _
  rw [← Equiv.sum_comp e (pathWeight M), Fintype.sum_prod_type, sum_comm (f := (M^n))]
  exact sum_congr rfl fun b _ => path_col M n b

end DiamondDimerizationEntropy.Honey
