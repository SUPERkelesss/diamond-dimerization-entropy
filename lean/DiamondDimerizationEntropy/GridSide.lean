module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridSide.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridPerimeter

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem side_inter (S T : Finset Cell) (d : Cell) :
    (side (S ∩ T) d).card ≤ (side S d).card + (side T d).card := by
  refine (card_le_card ?_).trans (card_union_le (side S d) (side T d))
  intro x hx
  simp only [side,mem_filter,mem_inter,mem_union] at hx ⊢
  by_cases h : x+d ∈ S
  · exact Or.inr ⟨hx.1.2,fun g => hx.2 ⟨h,g⟩⟩
  · exact Or.inl ⟨hx.1.1,h⟩

theorem side_box {l r : Cell} {N : ℕ}
    (bound : r.1-l.1+1 ≤ (N:ℤ) ∧ r.2.1-l.2.1+1 ≤ (N:ℤ) ∧ r.2.2-l.2.2+1 ≤ (N:ℤ))
    (d : Cell) (hd : d = e1 ∨ d = e2 ∨ d = e3) : (side (box l r) d).card ≤ N^2 := by
  let X := Icc l.1 r.1
  let Y := Icc l.2.1 r.2.1
  let Z := Icc l.2.2 r.2.2
  have hx : X.card ≤ N := by unfold X; rw [Int.card_Icc]; omega
  have hy : Y.card ≤ N := by unfold Y; rw [Int.card_Icc]; omega
  have hz : Z.card ≤ N := by unfold Z; rw [Int.card_Icc]; omega
  rw [sq]
  rcases hd with rfl | rfl | rfl
  · refine (card_le_card (t := ({r.1} : Finset ℤ) ×ˢ Y ×ˢ Z) ?_).trans ?_
    · intro p hp
      simp only [side,box,e1,Y,Z,mem_filter,mem_product,mem_Icc,mem_singleton,
        Prod.fst_add,Prod.snd_add] at hp ⊢
      omega
    · rw [card_product,card_singleton,one_mul,card_product]
      exact Nat.mul_le_mul hy hz
  · refine (card_le_card (t := X ×ˢ ({r.2.1} : Finset ℤ) ×ˢ Z) ?_).trans ?_
    · intro p hp
      simp only [side,box,e2,X,Z,mem_filter,mem_product,mem_Icc,mem_singleton,
        Prod.fst_add,Prod.snd_add] at hp ⊢
      omega
    · rw [card_product,card_product,card_singleton,one_mul]
      exact Nat.mul_le_mul hx hz
  · refine (card_le_card (t := X ×ˢ Y ×ˢ ({r.2.2} : Finset ℤ)) ?_).trans ?_
    · intro p hp
      simp only [side,box,e3,X,Y,mem_filter,mem_product,mem_Icc,mem_singleton,
        Prod.fst_add,Prod.snd_add] at hp ⊢
      omega
    · rw [card_product,card_product,card_singleton,mul_one]
      exact Nat.mul_le_mul hx hy

theorem side_slice {l r : Cell} {N : ℕ}
    (bound : r.1-l.1+1 ≤ (N:ℤ) ∧ r.2.1-l.2.1+1 ≤ (N:ℤ) ∧ r.2.2-l.2.2+1 ≤ (N:ℤ))
    {S : Finset Cell} (sub : S ⊆ box l r) (u w d : Cell) (hd : d = e1 ∨ d = e2 ∨ d = e3) :
    (side (S ∩ box u w) d).card ≤ (side S d).card + N^2 := by
  let a : Cell := (max l.1 u.1,max l.2.1 u.2.1,max l.2.2 u.2.2)
  let b : Cell := (min r.1 w.1,min r.2.1 w.2.1,min r.2.2 w.2.2)
  have eq : S ∩ box u w = S ∩ box a b := by
    ext p
    simp only [mem_inter]
    refine and_congr_right fun hp => ?_
    have hs := sub hp
    simp only [a,b,box,mem_product,mem_Icc,max_le_iff,le_min_iff] at hs ⊢
    tauto
  rw [eq]
  refine (side_inter S (box a b) d).trans (Nat.add_le_add_left (side_box ?_ d hd) _)
  simp only [a,b]
  omega

end DiamondDimerizationEntropy.Grid3
