module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetNorm.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace DiamondDimerizationEntropy.Minors
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def mass (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

private theorem mass_eq (x : ι → ℂ) : (mass x : ℂ) = star x ⬝ᵥ x := by
  rw [mass,Complex.ofReal_sum,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable [DecidableEq ι]

theorem unit_mass (U : Matrix ι ι ℂ) (h : U.conjTranspose * U = 1) (x : ι → ℂ) :
    mass (U *ᵥ x) = mass x := by
  apply Complex.ofReal_injective
  rw [mass_eq,mass_eq,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]

theorem diagonal_bound (A U : Matrix ι ι ℂ) (u : ι → ℂ)
    (h : U.conjTranspose * U = 1) (eq : A*U = U*Matrix.diagonal u)
    {C : ℝ} (b : ∀ i, ‖u i‖ ≤ C) (x : ι → ℂ) :
    mass (A *ᵥ x) ≤ C^2 * mass x := by
  have hx : U *ᵥ (U.conjTranspose *ᵥ x) = x := by
    rw [mulVec_mulVec,mul_eq_one_comm.mp h,one_mulVec]
  suffices aux : ∀ y, mass (A *ᵥ (U *ᵥ y)) ≤ C^2 * mass (U *ᵥ y) by
    simpa only [hx] using aux (U.conjTranspose *ᵥ x)
  intro y
  rw [mulVec_mulVec,eq,← mulVec_mulVec,unit_mass U h,unit_mass U h,mass,mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,Complex.norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b i) _) (sq_nonneg _)

end
end DiamondDimerizationEntropy.Minors
