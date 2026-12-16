module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetPeak.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetUnitary
public import DiamondDimerizationEntropy.BinetNorm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace DiamondDimerizationEntropy.Minors
open Matrix Finset
noncomputable section

def peak {ι : Type} [Fintype ι] (u : ι → ℂ) : ℝ := ∏ i, max 1 ‖u i‖

variable {ι : Type} [Fintype ι] [LinearOrder ι] (A U : Matrix ι ι ℂ) (u : ι → ℂ)
  (h : U.conjTranspose * U = 1) (eq : A*U = U*Matrix.diagonal u)
include h eq

theorem peak_bound (x : Finset ι → ℂ) :
    mass (lift A *ᵥ x) ≤ (peak u)^2 * mass x := by
  apply diagonal_bound _ _ _ (lift_unitary U h) (lift_spectrum A U u eq) _ x
  intro s
  rw [Complex.norm_prod]
  exact (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => le_max_right 1 ‖u i‖)).trans
    (prod_le_prod_of_subset_of_one_le₀ (subset_univ s)
      (fun i _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _))

theorem peak_witness : ∃ (z : ℂ) (x : Finset ι → ℂ),
    ‖z‖ = peak u ∧ x ≠ 0 ∧ lift A *ᵥ x = z • x := by
  let S := univ.filter fun i => 1 < ‖u i‖
  let x := fun i => lift U i S
  refine ⟨∏ i ∈ S, u i,x,?_,?_,?_⟩
  · rw [Complex.norm_prod]
    refine (prod_congr rfl (g := fun i => max 1 ‖u i‖) fun i hi =>
      (max_eq_right (mem_filter.mp hi).2.le).symm).trans ?_
    apply prod_subset (subset_univ S)
    intro i hi hn
    exact max_eq_left (le_of_not_gt fun lt => hn (mem_filter.mpr ⟨hi,lt⟩))
  · intro zero
    have col := congrArg (fun M : Matrix (Finset ι) (Finset ι) ℂ => M S S) (lift_unitary U h)
    change ((lift U).conjTranspose *ᵥ x) S = (1 : Matrix (Finset ι) (Finset ι) ℂ) S S at col
    simp [zero] at col
  · funext i
    change (lift A * lift U) i S = (∏ j ∈ S, u j) * lift U i S
    rw [lift_spectrum A U u eq,Matrix.mul_diagonal,mul_comm]

end
end DiamondDimerizationEntropy.Minors
