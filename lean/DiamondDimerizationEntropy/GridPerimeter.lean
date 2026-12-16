module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridPerimeter.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridAnnulus
public import DiamondDimerizationEntropy.GridArea

public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3 FlowHall Finset

theorem block_mem (D : Finset Cell) (l r : Cell) (m : ℕ) (sub : pad l r m ⊆ D)
    (x : Cell) (i : Bool) : site D x i ∈ block D l r m ↔ x ∈ pad l r m := by
  constructor
  · intro hx
    obtain ⟨y,hy,j,eq⟩ := mem_packet.mp hx
    rw [((site_eq D (sub hy) _ _).mp eq).1]
    exact hy
  · exact fun hx => mem_packet.mpr ⟨x,hx,i,rfl⟩

theorem tail_block (σ : Stack) (D : Finset Cell) (l r : Cell) (m : ℕ)
    (sub : pad l r m ⊆ D) (e : Bond σ D) :
    tail σ D e ∈ block D l r m ↔ e.val.1 ∈ pad l r m :=
  block_mem D l r m sub _ _

theorem perimeter (σ : Stack) (D : Finset Cell) {l r : Cell} {m N : ℕ}
    (sub : pad l r m ⊆ D)
    (bound : r.1-l.1+1+2*(m:ℤ) ≤ N ∧ r.2.1-l.2.1+1+2*(m:ℤ) ≤ N ∧
      r.2.2-l.2.2+1+2*(m:ℤ) ≤ N) :
    (border (tail σ D) (head σ D) (block D l r 0)).card +
      (border (tail σ D) (head σ D) (block D l r m)).card ≤ 96*N^2 := by
  have area (j : ℕ) (hj : j ≤ m) :
      (border (tail σ D) (head σ D) (block D l r j)).card ≤ 48*N^2 := by
    have small : pad l r j ⊆ D := (pad_mono l r hj).trans sub
    exact chart_area _ _ (u := down l j) (v := up r j) (chart σ D) small
      (by simp only [down,up]; omega) (by simp only [down,up]; omega)
      (by simp only [down,up]; omega)
  have a := area 0 (Nat.zero_le m)
  have b := area m le_rfl
  omega

end DiamondDimerizationEntropy.GridIce
