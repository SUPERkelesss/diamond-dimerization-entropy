module

/- Adapted from ice-residual-entropy/lean/IceEntropy/EditTransfer.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.LocalEdit
open Finset

theorem transfer {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (w f : Ω → ℝ)
    (E A : Ω → Prop) [DecidablePred E] [DecidablePred A]
    (e : {x // E x} → Ω × Λ) (inj : Function.Injective e)
    (target : ∀ x, A (e x).1) (keep : ∀ x, f x.val = f (e x).1)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    {c : ℝ} (hc : 0 ≤ c) (bound : ∀ x, w x.val ≤ c * w (e x).1) :
    (∑ x, if E x then w x * f x else 0) ≤
      (c * Fintype.card Λ) * ∑ x, if A x then w x * f x else 0 := by
  classical
  let g := fun p : Ω × Λ => c * (if A p.1 then w p.1 * f p.1 else 0)
  have hg (p : Ω × Λ) : 0 ≤ g p := by
    apply mul_nonneg hc
    split
    · exact mul_nonneg (hw _) (hf _)
    · exact le_rfl
  calc
    _ = ∑ x : {x // E x}, w x.val * f x.val := by
      rw [← sum_filter]
      exact sum_subtype _ (by simp) _
    _ ≤ ∑ p ∈ univ.image e, g p := by
      rw [sum_image inj.injOn]
      refine sum_le_sum fun x _ => ?_
      unfold g
      rw [ite_eq_left (target x),← mul_assoc,keep x]
      exact mul_le_mul_of_nonneg_right (bound x) (hf _)
    _ ≤ ∑ p, g p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hg p)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [g,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      ring

end DiamondDimerizationEntropy.LocalEdit
