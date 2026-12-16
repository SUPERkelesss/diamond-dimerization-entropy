module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetCompound.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetExpansion
public import DiamondDimerizationEntropy.BinetIndex

@[expose] public section
namespace DiamondDimerizationEntropy.Minors
open Finset

theorem cauchy_binet {ι : Type} [Fintype ι] [LinearOrder ι] {k : ℕ}
    (A : Matrix (Fin k) ι ℂ) (B : Matrix ι (Fin k) ℂ) :
    (A*B).det = ∑ s : Pick ι k,
      (A.submatrix id (enum s)).det * (B.submatrix (enum s) id).det := by
  rw [tuples,enumerate (fun f : Fin k → ι => (A.submatrix id f).det * ∏ i, B (f i) i)
    (fun f hf => by rw [repeated A f hf,zero_mul])]
  refine sum_congr rfl fun s _ => ?_
  rw [Matrix.det_apply' (B.submatrix (enum s) id),mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [show A.submatrix id (fun i => enum s (e i)) =
    (A.submatrix id (enum s)).submatrix id e from rfl,Matrix.det_permute',mul_comm _ (A.submatrix id (enum s)).det,
    mul_assoc]
  rfl

noncomputable def compound {ι : Type} [LinearOrder ι] (k : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Pick ι k) (Pick ι k) ℂ :=
  Matrix.of fun s t => (A.submatrix (enum s) (enum t)).det

theorem compound_mul {ι : Type} [Fintype ι] [LinearOrder ι] (k : ℕ)
    (A B : Matrix ι ι ℂ) : compound k (A*B) = compound k A * compound k B := by
  ext s t
  exact cauchy_binet (A.submatrix (enum s) id) (B.submatrix id (enum t))

end DiamondDimerizationEntropy.Minors
