module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridChosen.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCharge
public import DiamondDimerizationEntropy.GridSide
public import DiamondDimerizationEntropy.GridSplice

public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3 Finset FlowHall

private theorem in_band {V E : Type} [Fintype E] [DecidableEq V]
    (f : E → V) (I O : Finset V) (e : E) :
    e ∈ between f I O ↔ f e ∉ I ∧ f e ∈ O := by simp [between]

theorem chosen_side (σ : Stack) (D : Finset Cell) {l r : Cell} {m N : ℕ}
    (sub : pad l r m ⊆ D) (width : Width l r m N) (S : Finset (Vertex D))
    (u w d : Cell) (hd : d = e1 ∨ d = e2 ∨ d = e3) :
    (side (chosen D l r m S ∩ box u w) d).card ≤ 3*N^2 +
      4*(border (tail σ D) (head σ D) S ∩
        between (tail σ D) (block D l r 0) (block D l r m)).card := by
  let A := border (tail σ D) (head σ D) S ∩
    between (tail σ D) (block D l r 0) (block D l r m)
  let B := defect (tail σ D) (head σ D) (loc D) A
  let Good := fun x => x ∈ pad l r m ∧ x ∉ box l r ∧ x ∉ B
  have sm : pad l r 0 ⊆ D := (pad_mono l r (Nat.zero_le _)).trans sub
  have free {x : Cell} (hx : Good x) (i : Bool) (e : Bond σ D)
      (he : tail σ D e = site D x i) : tail σ D e ∈ S ↔ head σ D e ∈ S := by
    by_contra hn
    have ht : e ∈ between (tail σ D) (block D l r 0) (block D l r m) := by
      rw [in_band,he,block_mem D l r 0 sm,block_mem D l r m sub,pad_zero]
      exact ⟨hx.2.1,hx.1⟩
    exact hx.2.2 (mem_union.mpr (Or.inl (mem_image.mpr
      ⟨e,mem_inter.mpr ⟨(mem_border _ _).mpr hn,ht⟩,by
        rw [Function.comp_apply,he,site_loc D (sub hx.1)]⟩)))
  have transfer {x y : Cell} (hx : Good x) (hy : Good y) {i j : Bool}
      (e : linked (tail σ D) (head σ D) (site D x i) (site D y j)) :
      site D x i ∈ S ↔ site D y j ∈ S := by
    obtain ⟨k,⟨ha,hb⟩|⟨ha,hb⟩⟩ := e
    · rw [← ha,← hb]
      exact free hx i k ha
    · rw [← ha,← hb]
      exact (free hy j k ha).symm
  have within {x : Cell} (hx : Good x) (i : Bool) : site D x false ∈ S ↔ site D x i ∈ S := by
    cases i
    · rfl
    · exact transfer hx hx ((chart σ D).withinCell x (sub hx.1))
  let P := side (pad l r m) d
  let Q := (side (box l r) (-d)).image (fun y => y-d)
  let T := B.image (fun y => y-d)
  have cover : side (chosen D l r m S) d ⊆ (P ∪ Q) ∪ (B ∪ T) := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_filter.mp hx
    obtain ⟨hp,hb,hi⟩ := mem_filter.mp hs
    simp only [mem_union]
    by_cases hy : x+d ∈ pad l r m
    · by_cases he : x+d ∈ box l r
      · exact Or.inl (Or.inr (mem_image.mpr ⟨x+d,mem_filter.mpr
          ⟨he,by simpa using hb⟩,add_sub_cancel_right x d⟩))
      by_cases bx : x ∈ B
      · exact Or.inr (Or.inl bx)
      by_cases by' : x+d ∈ B
      · exact Or.inr (Or.inr (mem_image.mpr ⟨x+d,by',add_sub_cancel_right x d⟩))
      have gx : Good x := ⟨hp,hb,bx⟩
      have gy : Good (x+d) := ⟨hy,he,by'⟩
      obtain ⟨i,j,hij⟩ := (chart σ D).across d (by simpa using hd) x (sub hp) (sub hy)
      exact (hn (mem_filter.mpr ⟨hy,he,(within gy j).mpr
        ((transfer gx gy hij).mp ((within gx i).mp hi))⟩)).elim
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hp,hy⟩))
  unfold Width at width
  have outer : (up r m).1-(down l m).1+1 ≤ (N:ℤ) ∧
      (up r m).2.1-(down l m).2.1+1 ≤ (N:ℤ) ∧
      (up r m).2.2-(down l m).2.2+1 ≤ (N:ℤ) := by simp only [up,down]; omega
  have op : P.card ≤ N^2 := side_box outer d hd
  have iq : Q.card ≤ N^2 := card_image_le.trans ((side_neg (box l r) d).trans_le
    (side_box (by omega) d hd))
  have db : B.card ≤ 2*A.card := defect_card _ _ _ _
  have dt : T.card ≤ B.card := card_image_le
  have bnd := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  refine (side_slice outer (filter_subset _ _ : chosen D l r m S ⊆ pad l r m) u w d hd).trans ?_
  change (side (chosen D l r m S) d).card + N^2 ≤ 3*N^2 + 4*A.card
  omega

end DiamondDimerizationEntropy.GridIce
