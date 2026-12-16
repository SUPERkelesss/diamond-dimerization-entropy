module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridCross.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridShell
public import DiamondDimerizationEntropy.GridChart

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

variable {V E : Type} [Fintype E] [DecidableEq V] (l r : E → V)
  {w : Cell → Bool → V} {π : V → Cell} {D : Finset Cell} {u v : Cell}

theorem packets_near (h : Chart l r w π D) {x : Cell} {i : Bool} {e : E}
    (hx : x ∈ D) (hit : l e = w x i ∨ r e = w x i) :
    l e ∈ packet w (cube x 1) ∧ r e ∈ packet w (cube x 1) := by
  have self : x ∈ cube x 1 := by simp [mem_cube]
  rw [mem_packet,mem_packet]
  rcases hit with eq | eq
  · exact ⟨⟨x,self,i,eq⟩,h.neighbor x hx i _ ⟨e,.inl ⟨eq,rfl⟩⟩⟩
  · exact ⟨h.neighbor x hx i _ ⟨e,.inr ⟨rfl,eq⟩⟩,⟨x,self,i,eq⟩⟩

theorem crossing (h : Chart l r w π D) (hd : box u v ⊆ D) {e : E}
    (cross : ¬(l e ∈ packet w (box u v) ↔ r e ∈ packet w (box u v))) :
    ∃ x ∈ shell u v, ∃ i, l e = w x i ∨ r e = w x i := by
  have hit : ∃ x ∈ box u v, ∃ i, l e = w x i ∨ r e = w x i := by
    by_cases hl : l e ∈ packet w (box u v)
    · obtain ⟨x,hx,i,eq⟩ := mem_packet.mp hl
      exact ⟨x,hx,i,.inl eq⟩
    · have hr : r e ∈ packet w (box u v) := by
        by_contra hn
        exact cross (iff_of_false hl hn)
      obtain ⟨x,hx,i,eq⟩ := mem_packet.mp hr
      exact ⟨x,hx,i,.inr eq⟩
  obtain ⟨x,hx,i,hi⟩ := hit
  refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,i,hi⟩
  by_contra hn
  have sub : cube x 1 ⊆ box u v := by
    intro y hy
    simp only [mem_cube,abs_le,box,mem_product,mem_Icc] at hx hy ⊢
    omega
  obtain ⟨hl,hr⟩ := packets_near l r h (hd hx) hi
  exact cross (iff_of_true (packet_mono sub hl) (packet_mono sub hr))

end DiamondDimerizationEntropy.Grid3
