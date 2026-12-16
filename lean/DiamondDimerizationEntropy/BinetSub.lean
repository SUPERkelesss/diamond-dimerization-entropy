module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetSub.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetNorm
import Mathlib.Basic.Complex.BigOperators

@[expose] public section
namespace DiamondDimerizationEntropy.Minors
open Finset Matrix
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sub_bound (A : Matrix κ κ ℂ) (M : Matrix ι ι ℝ)
    (p q : ι → κ) (hp : Function.Injective p) (hq : Function.Injective q)
    (e : ∀ i j, A (p i) (q j) = (M i j : ℂ)) {R : ℝ}
    (h : ∀ y, mass (A *ᵥ y) ≤ R^2 * mass y) (x : ι → ℝ) :
    ∑ i, (M.mulVec x i)^2 ≤ R^2 * ∑ i, (x i)^2 := by
  classical
  let y := Function.extend q (fun i => (x i:ℂ)) (fun _ => 0)
  have yq (i) : y (q i) = x i := hq.extend_apply _ _ _
  have yo (j) (hj : j ∉ univ.image q) : y j = 0 := by
    simp only [mem_image,mem_univ,true_and] at hj
    simp [y,hj]
  have ym : mass y = ∑ i, (x i)^2 := by
    unfold mass
    rw [← sum_subset (subset_univ (univ.image q)) (fun j _ hj => by simp [yo _ hj]),
      sum_image hq.injOn]
    simp [yq,Complex.norm_real,Real.norm_eq_abs]
  have comp (i) : (A *ᵥ y) (p i) = (M.mulVec x i : ℂ) := by
    simp only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
    rw [← sum_subset (subset_univ (univ.image q)) (fun j _ hj => by simp [yo _ hj]),
      sum_image hq.injOn]
    simp only [e,yq]
  rw [← ym]
  apply le_trans _ (h y)
  unfold mass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image p))
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image hp.injOn]
  simp [comp,Complex.norm_real,Real.norm_eq_abs]

end

end DiamondDimerizationEntropy.Minors
