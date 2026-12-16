module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetExpansion.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic

public section
namespace DiamondDimerizationEntropy.Minors
open Finset

theorem tuples {ι : Type} [Fintype ι] {k : ℕ} (A : Matrix (Fin k) ι ℂ)
    (B : Matrix ι (Fin k) ℂ) :
    (A * B).det = ∑ f : Fin k → ι, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [Matrix.det_apply',Matrix.mul_apply,prod_univ_sum,Fintype.piFinset_univ,
    Matrix.submatrix_apply,id_eq,prod_mul_distrib,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem repeated {ι : Type} {k : ℕ} (A : Matrix (Fin k) ι ℂ)
    (f : Fin k → ι) (hf : ¬ Function.Injective f) : (A.submatrix id f).det = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,eq,ne⟩ := hf
  exact Matrix.det_zero_of_column_eq ne fun x => by simp [eq]

end DiamondDimerizationEntropy.Minors
