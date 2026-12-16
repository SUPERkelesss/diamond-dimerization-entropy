module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridCover.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBoundary
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem covered_iso (S B : Finset Cell)
    (h : ∀ d ∈ ({e1,e2,e3} : Finset Cell), ∀ x ∈ side S d, x ∈ B ∨ x+d ∈ B) :
    S.card^2 ≤ (2*B.card)^3 := by
  have bound (d : Cell) (hd : d ∈ ({e1,e2,e3} : Finset Cell)) :
      (side S d).card ≤ 2*B.card := by
    have sub : side S d ⊆ B ∪ B.image (fun x => x-d) := by
      intro x hx
      apply mem_union.mpr
      exact (h d hd x hx).imp_right fun he => mem_image.mpr ⟨x+d,he,add_sub_cancel_right x d⟩
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [pow_succ (2*B.card) 2, sq (2*B.card)]
  exact (iso S).trans (Nat.mul_le_mul (Nat.mul_le_mul (bound e1 (by simp))
    (bound e2 (by simp))) (bound e3 (by simp)))

theorem two_types (S T B : Finset Cell)
    (hS : ∀ d ∈ ({e1,e2,e3} : Finset Cell), ∀ x ∈ side S d, x ∈ B ∨ x+d ∈ B)
    (hT : ∀ d ∈ ({e1,e2,e3} : Finset Cell), ∀ x ∈ side T d, x ∈ B ∨ x+d ∈ B) :
    (S.card+T.card)^2 ≤ (4*B.card)^3 := by
  have bound : (max S.card T.card)^2 ≤ (2*B.card)^3 := by
    rcases le_total S.card T.card with e|e
    · rw [max_eq_right e]
      exact covered_iso T B hT
    · rw [max_eq_left e]
      exact covered_iso S B hS
  calc
    _ ≤ (2*max S.card T.card)^2 := by
      rw [two_mul]
      exact Nat.pow_le_pow_left (Nat.add_le_add (le_max_left _ _) (le_max_right _ _)) _
    _ ≤ 8*(2*B.card)^3 := by
      rw [mul_pow]
      exact Nat.mul_le_mul (by decide) bound
    _ = _ := by ring

end DiamondDimerizationEntropy.Grid3
