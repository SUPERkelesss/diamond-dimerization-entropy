module

/- Adapted from ice-residual-entropy/lean/IceEntropy/EditProduct.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecialFunctions.Exp

public section
namespace DiamondDimerizationEntropy.LocalEdit
open Finset

theorem exponential {Ω I : Type} [Fintype Ω] (w : Ω → ℝ) (g : I → Ω → ℝ) (S : Finset I)
    (_hw : ∀ x, 0 ≤ w x)
    (test : ∀ i ∈ S, ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) →
      (∀ x y, (∀ j ∈ S, j ≠ i → g j x = g j y) → f x = f y) →
      (∑ x, w x * f x * Real.exp (g i x)) ≤ ∑ x, w x * f x) :
    (∑ x, w x * Real.exp (∑ i ∈ S, g i x)) ≤ ∑ x, w x := by
  classical
  suffices aux : ∀ T ⊆ S, (∑ x, w x * Real.exp (∑ i ∈ T, g i x)) ≤ ∑ x, w x from
    aux S Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro sub
    have st : T ⊆ S := (subset_insert _ _).trans sub
    have step := test i (sub (mem_insert_self _ _))
      (fun x => Real.exp (∑ j ∈ T, g j x)) (fun _ => (Real.exp_pos _).le)
      (fun x y eq => congrArg Real.exp (sum_congr rfl fun j hj =>
        eq j (st hj) (fun e => hi (e ▸ hj))))
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (step.trans (ih st))
    rw [sum_insert hi,add_comm,Real.exp_add,mul_assoc]

end DiamondDimerizationEntropy.LocalEdit
