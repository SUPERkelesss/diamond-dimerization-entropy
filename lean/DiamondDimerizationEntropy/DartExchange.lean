module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartExchange.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DartReturn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace DiamondDimerizationEntropy.Trail
open Finset
noncomputable section

/-- A partial pairing consumes at most half of the per-pair error.
Points left unmatched pay their own nonnegative toll. -/
theorem exchange {α : Type} (P : Finset α) (F b : α → ℝ) (R : α → α → Prop)
    {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ x ∈ P, 0 ≤ b x)
    (sym : ∀ x y, R x y → R y x)
    (unique : ∀ x y z, R x y → R x z → y = z)
    (pair : ∀ x ∈ P, ∀ y ∈ P, R x y → F x + F y ≤ 2*ε)
    (lose : ∀ x ∈ P, (∀ y ∈ P, ¬R x y) → F x ≤ b x) :
    (∑ x ∈ P, F x) ≤ P.card*ε + ∑ x ∈ P, b x := by
  classical
  let S := P.filter (fun x => ∃ y ∈ P, R x y)
  have sub : S ⊆ P := filter_subset _ _
  have m (x : ↥S) : ∃ y : ↥S, R x.val y.val := by
    obtain ⟨p,y,a,r⟩ := mem_filter.mp x.property
    exact ⟨⟨y,mem_filter.mpr ⟨a,x.val,p,sym _ _ r⟩⟩,r⟩
  choose f g using m
  have inv : Function.Involutive f := fun x => Subtype.ext
    (unique _ _ _ (g (f x)) (sym _ _ (g x)))
  have good : (∑ x ∈ S, F x) ≤ S.card*ε := by
    have u := sum_le_sum (s := univ) (fun (x : ↥S) _ =>
      pair x.val (sub x.property) (f x).val (sub (f x).property) (g x))
    have perm : (∑ x : ↥S, F (f x).val) = ∑ x : ↥S, F x.val :=
      Equiv.sum_comp (inv.toPerm) (fun x => F x.val)
    rw [sum_add_distrib, perm,
      sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at u
    rw [← sum_attach]
    change (∑ x : ↥S, F x.val) ≤ _
    linarith
  have bad : (∑ x ∈ P \ S, F x) ≤ ∑ x ∈ P, b x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := P \ S) (f := b) (t := P) sdiff_subset
      (fun x hx _ => hb x hx))
    apply sum_le_sum
    intro x hx
    obtain ⟨p,a⟩ := mem_sdiff.mp hx
    exact lose x p (fun y hy r => a (mem_filter.mpr ⟨p,y,hy,r⟩))
  rw [← sum_sdiff (f := F) sub,add_comm]
  exact add_le_add (good.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub)) he)) bad
end

end DiamondDimerizationEntropy.Trail
