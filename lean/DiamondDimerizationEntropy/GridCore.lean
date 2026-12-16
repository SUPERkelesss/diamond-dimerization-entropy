module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridCore.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridSlab
public import DiamondDimerizationEntropy.GridErase

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3

def loCore (o : Cell) (R H : ℕ) : Cell := (o.1-↑(R-H),o.2.1-↑(R-H),o.2.2-H)
def hiCore (o : Cell) (R H : ℕ) : Cell := (o.1+↑(R-H),o.2.1+↑(R-H),o.2.2-H)

theorem box_core (o : Cell) (R H : ℕ) :
    box (loCore o R H) (hiCore o R H) = plane (lower o H) (R-H) := rfl

theorem core_pad (o : Cell) (R m : ℕ) (le : m+1 ≤ R) {x : Cell}
    (h : x ∈ pad (loCore o R (m+1)) (hiCore o R (m+1)) m) :
    x ∈ cube o (2*R) ∧ x.2.2 < o.2.2 := by
  simp only [pad,box,down,up,loCore,hiCore,mem_product,mem_Icc] at h
  rw [mem_cube]
  simp only [abs_le]
  omega

theorem core_width (o : Cell) (R m N : ℕ) (le : m+1 ≤ R) (h : 2*R+1 ≤ N) :
    Width (loCore o R (m+1)) (hiCore o R (m+1)) m N := by
  simp only [Width,loCore,hiCore]
  omega

theorem slab_cube (o : Cell) (R H : ℕ) (h : H ≤ R) : slab o R H ⊆ cube o (2*R) := by
  intro x hx
  simp only [slab,box,mem_product,mem_Icc] at hx
  rw [mem_cube]
  simp only [abs_le]
  omega

end DiamondDimerizationEntropy.GridIce
