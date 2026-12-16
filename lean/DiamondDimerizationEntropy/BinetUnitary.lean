module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetUnitary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetDiagonal
public import DiamondDimerizationEntropy.BinetFock

public section
namespace DiamondDimerizationEntropy.Minors
open Finset
variable {ι : Type} [LinearOrder ι]

theorem lift_diag (u : ι → ℂ) :
    lift (Matrix.diagonal u) = Matrix.diagonal (fun s : Finset ι => ∏ i ∈ s, u i) := by
  ext s t
  by_cases h : t.card = s.card
  · let S : Pick ι s.card := ⟨s,rfl⟩
    let T : Pick ι s.card := ⟨t,h⟩
    change lift (Matrix.diagonal u) S.val T.val = _
    rw [lift_eq,compound_diag]
    by_cases e : s = t
    · rw [show S = T from Subtype.ext e,Matrix.diagonal_apply_eq]
      conv_rhs => rw [e,Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ (show S ≠ T from fun f => e (congrArg Subtype.val f)),
        Matrix.diagonal_apply_ne _ e]
  · rw [lift_off _ _ _ h,Matrix.diagonal_apply_ne _ (fun e => h (congrArg card e.symm))]

theorem lift_one : lift (1 : Matrix ι ι ℂ) = 1 := by
  rw [← Matrix.diagonal_one,lift_diag]
  simp

theorem lift_star (A : Matrix ι ι ℂ) : lift A.conjTranspose = (lift A).conjTranspose := by
  ext s t
  rw [Matrix.conjTranspose_apply]
  by_cases h : t.card = s.card
  · let S : Pick ι s.card := ⟨s,rfl⟩
    let T : Pick ι s.card := ⟨t,h⟩
    change lift A.conjTranspose S.val T.val = star (lift A T.val S.val)
    rw [lift_eq,lift_eq,compound_star,Matrix.conjTranspose_apply]
  · rw [lift_off _ _ _ h,lift_off _ _ _ (Ne.symm h),star_zero]

variable [Fintype ι]

theorem lift_unitary (U : Matrix ι ι ℂ) (h : U.conjTranspose * U = 1) :
    (lift U).conjTranspose * lift U = 1 := by
  rw [← lift_star,← lift_mul,h,lift_one]

theorem lift_spectrum (A U : Matrix ι ι ℂ) (u : ι → ℂ)
    (eq : A*U = U*Matrix.diagonal u) :
    lift A * lift U = lift U * Matrix.diagonal (fun s : Finset ι => ∏ i ∈ s, u i) := by
  rw [← lift_mul,eq,lift_mul,lift_diag]

end DiamondDimerizationEntropy.Minors
