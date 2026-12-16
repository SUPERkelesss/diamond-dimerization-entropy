module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridPad.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridShell

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

def down (x : Cell) (m : ℕ) : Cell := (x.1-m,x.2.1-m,x.2.2-m)
def up (x : Cell) (m : ℕ) : Cell := (x.1+m,x.2.1+m,x.2.2+m)
def pad (l r : Cell) (m : ℕ) := box (down l m) (up r m)

@[simp] theorem pad_zero (l r : Cell) : pad l r 0 = box l r := by
  simp [pad,down,up]

theorem pad_mono (l r : Cell) : Monotone (pad l r) := by
  intro m n h x hx
  simp only [pad,box,down,up,mem_product,mem_Icc] at hx ⊢
  omega

theorem pad_add (l r : Cell) (m n : ℕ) :
    pad (down l m) (up r m) n = pad l r (m+n) := by
  simp only [pad,down,up,Nat.cast_add,sub_sub,add_assoc]

theorem pad_near {l r x y : Cell} {m n : ℕ} (hx : x ∈ pad l r m) (hy : y ∈ cube x n) :
    y ∈ pad l r (m+n) := by
  simp only [pad,box,down,up,mem_product,mem_Icc] at hx ⊢
  rw [mem_cube] at hy
  simp only [abs_le] at hy
  omega

theorem shell_far {l r x y : Cell} {a b n : ℕ}
    (hx : x ∈ shell (down l b) (up r b)) (hy : y ∈ cube x n) (h : a+n < b) :
    y ∉ pad l r a := by
  have edge := (mem_filter.mp hx).2
  simp only [pad,box,down,up,mem_product,mem_Icc] at edge ⊢
  rw [mem_cube] at hy
  simp only [abs_le] at hy
  omega

end DiamondDimerizationEntropy.Grid3
