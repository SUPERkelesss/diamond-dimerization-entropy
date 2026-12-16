module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsProduct.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset

theorem product_bound {I J X Ω : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Ω]
    (f : X → ℝ) (p : Ω → ℝ) (e : Ω → (I → X) × (J → Bool)) (inj : Function.Injective e)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x)
    (bound : ∀ x, p x ≤ c * ∏ i, f ((e x).1 i)) :
    ∑ x, p x ≤ c * 2^(Fintype.card J) * (∑ x, f x)^(Fintype.card I) := by
  classical
  let g := fun y : (I → X) × (J → Bool) => c * ∏ i, f (y.1 i)
  calc
    _ ≤ ∑ x, g (e x) := sum_le_sum fun x _ => bound x
    _ = ∑ y ∈ univ.image e, g y := (sum_image inj.injOn).symm
    _ ≤ ∑ y, g y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => mul_nonneg hc (prod_nonneg fun i _ => hf _))
    _ = _ := by
      have eq := Fintype.prod_sum (fun (_ : I) (x : X) => f x)
      rw [prod_const,card_univ] at eq
      rw [Fintype.sum_prod_type,eq]
      simp only [g,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
      rw [mul_left_comm,mul_assoc]

end DiamondDimerizationEntropy.PairGraph
