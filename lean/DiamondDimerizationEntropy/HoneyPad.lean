module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyPad.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyEmbedLaw

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
variable {n : ℕ} [NeZero n]

theorem row_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (S T : Mask n) :
    row a b S T ≤ (1+1/b)*∑ l : Bool, ∑ r : Bool, ringSum a b (left S l) (right T r) := by
  let f := fun w : Move n => (w.1,w.2 (0-1),embed w)
  have inj : Function.Injective f := fun _ _ h =>
    embed_inj n (congrArg (fun p => p.2.2) h)
  let W := fun p : Bool × Bool × Choices (n+2) =>
    if cyclic (left S p.1) (right T p.2.1) p.2.2 then weight a b (left S p.1) p.2.2 else 0
  have nn (p) : 0 ≤ W p := by
    unfold W
    split
    · exact weight_nn ha hb.le _ _
    · exact le_rfl
  have c : 0 ≤ 1 + 1/b := by positivity
  calc
    _ ≤ ∑ w, (1+1/b) * W (f w) := by
      apply sum_le_sum
      intro w _
      by_cases h : legal S T w
      · simp only [W,f,h,embed_legal S T w h,ite_true,embed_weight]
        rw [← mul_assoc]
        apply le_mul_of_one_le_left (weight_nn ha hb.le _ _)
        cases w.1
        · simp only [Bool.false_eq_true,ite_false,mul_one]
          exact le_add_of_nonneg_right (by positivity)
        · simp only [ite_true,add_mul,one_mul,div_mul_cancel₀ _ hb.ne']
          exact le_add_of_nonneg_left hb.le
      · rw [ite_eq_right h]
        exact mul_nonneg c (nn _)
    _ ≤ (1+1/b) * ∑ p, W p := by
      rw [← mul_sum,← sum_image inj.injOn]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => nn p)) c
    _ = _ := by simp only [Fintype.sum_prod_type,W,ringSum]

end DiamondDimerizationEntropy.Honey
