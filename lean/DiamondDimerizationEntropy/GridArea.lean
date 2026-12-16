module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridArea.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCross
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset FlowHall

variable {u v : Cell} {N : ℕ}

theorem shell_area (h₁ : v.1-u.1+1 ≤ (N : ℤ)) (h₂ : v.2.1-u.2.1+1 ≤ (N : ℤ))
    (h₃ : v.2.2-u.2.2+1 ≤ (N : ℤ)) : (shell u v).card ≤ 6*N^2 := by
  let X := Icc u.1 v.1
  let Y := Icc u.2.1 v.2.1
  let Z := Icc u.2.2 v.2.2
  let A := ({u.1,v.1} : Finset ℤ) ×ˢ Y ×ˢ Z
  let B := X ×ˢ ({u.2.1,v.2.1} : Finset ℤ) ×ˢ Z
  let C := X ×ˢ Y ×ˢ ({u.2.2,v.2.2} : Finset ℤ)
  have sub : shell u v ⊆ A ∪ (B ∪ C) := by
    intro p hp
    simp only [shell,box,mem_filter,mem_product,A,B,C,X,Y,Z,mem_union,mem_insert,
      mem_singleton] at hp ⊢
    tauto
  have pair (a b : ℤ) : ({a,b} : Finset ℤ).card ≤ 2 := by
    simpa using card_insert_le a ({b} : Finset ℤ)
  have hx : X.card ≤ N := by unfold X; rw [Int.card_Icc]; omega
  have hy : Y.card ≤ N := by unfold Y; rw [Int.card_Icc]; omega
  have hz : Z.card ≤ N := by unfold Z; rw [Int.card_Icc]; omega
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add_left (card_union_le B C) A.card).trans ?_
  simp only [A,B,C,card_product]
  refine (Nat.add_le_add (Nat.mul_le_mul (pair _ _) (Nat.mul_le_mul hy hz))
    (Nat.add_le_add (Nat.mul_le_mul hx (Nat.mul_le_mul (pair _ _) hz))
      (Nat.mul_le_mul hx (Nat.mul_le_mul hy (pair _ _))))).trans_eq ?_
  ring

theorem chart_area {V E : Type} [Fintype E] [DecidableEq V] (l r : E → V)
    {w : Cell → Bool → V} {π : V → Cell} {D : Finset Cell}
    (h : Chart l r w π D) (sub : box u v ⊆ D)
    (h₁ : v.1-u.1+1 ≤ (N : ℤ)) (h₂ : v.2.1-u.2.1+1 ≤ (N : ℤ))
    (h₃ : v.2.2-u.2.2+1 ≤ (N : ℤ)) :
    (border l r (packet w (box u v))).card ≤ 48*N^2 := by
  have small : shell u v ⊆ D := (filter_subset _ _).trans sub
  have adj : border l r (packet w (box u v)) ⊆ touch l r (packet w (shell u v)) := by
    intro e he
    obtain ⟨x,hx,i,hit⟩ := crossing l r h sub ((mem_border l r).mp he)
    exact (mem_touch l r).mpr (hit.imp (fun eq => mem_packet.mpr ⟨x,hx,i,eq⟩)
      (fun eq => mem_packet.mpr ⟨x,hx,i,eq⟩))
  have card : (packet w (shell u v)).card ≤ (shell u v).card * 2 := by
    apply card_biUnion_le_card_mul
    intro x _
    simpa using card_insert_le (w x false) ({w x true} : Finset V)
  refine (card_le_card adj).trans ((touch_card l r _ 4
    (fun x hx => h.degree x (packet_mono small hx))).trans ?_)
  refine (Nat.mul_le_mul_left 4 (card.trans
    (Nat.mul_le_mul_right 2 (shell_area h₁ h₂ h₃)))).trans_eq ?_
  ring

end DiamondDimerizationEntropy.Grid3
