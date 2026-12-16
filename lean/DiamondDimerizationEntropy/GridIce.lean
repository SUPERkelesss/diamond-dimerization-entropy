module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridIce.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube
import Mathlib.Tactic.FinCases

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3 Finset

abbrev Stack := ℤ → Bool

def off (s : Bool) : Fin 4 → Cell
  | 0 => 0
  | 1 => if s then e1 else -e1
  | 2 => if s then e2 else -e2
  | 3 => e3

def dst (σ : Stack) (i : Fin 4) (x : Cell) := x + off (σ x.2.2) i
def src (σ : Stack) (i : Fin 4) (x : Cell) := x - off (σ x.2.2) i

@[simp] theorem src_dst (σ : Stack) (i : Fin 4) (x : Cell) :
    src σ i (dst σ i x) = x := by
  unfold src dst
  fin_cases i <;> cases e : σ x.2.2 <;> simp [off,e,e1,e2]

@[simp] theorem dst_src (σ : Stack) (i : Fin 4) (x : Cell) :
    dst σ i (src σ i x) = x := by
  unfold src dst
  fin_cases i <;> cases e : σ x.2.2 <;> simp [off,e,e1,e2]

@[simp] theorem dst_zero (σ : Stack) (x : Cell) : dst σ 0 x = x := by simp [dst,off]
@[simp] theorem src_zero (σ : Stack) (x : Cell) : src σ 0 x = x := by simp [src,off]

theorem dst_mem (σ : Stack) (i : Fin 4) (x : Cell) : dst σ i x ∈ cube x 1 := by
  rw [mem_cube]
  unfold dst
  fin_cases i <;> cases σ x.2.2 <;> simp [off,e1,e2,e3]

theorem src_mem (σ : Stack) (i : Fin 4) (x : Cell) : src σ i x ∈ cube x 1 := by
  apply symm_mem_cube
  simpa using dst_mem σ i (src σ i x)

theorem forward (σ : Stack) (d : Cell) (hd : d ∈ ({e1,e2,e3} : Finset Cell)) (x : Cell) :
    ∃ i, dst σ i x = x+d ∨ dst σ i (x+d) = x := by
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · refine ⟨1,?_⟩
    cases e : σ x.2.2 <;> simp [dst,off,e1,e,add_assoc,Prod.mk_add_mk]
  · refine ⟨2,?_⟩
    cases e : σ x.2.2 <;> simp [dst,off,e2,e,add_assoc,Prod.mk_add_mk]
  · exact ⟨3,.inl rfl⟩

end DiamondDimerizationEntropy.GridIce
