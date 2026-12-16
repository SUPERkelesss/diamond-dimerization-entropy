module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsSwap.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRestrict
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

structure Rotation (p : Equiv.Perm (Fin 4)) where
  A : Cell ≃ Cell
  linear : ∀ x y, A (x+y) = A x + A y
  dirs : ∀ i, A (off true i) + off true (p 0) = off true (p i)
  small : ∀ n : ℕ, ∀ x ∈ cube 0 n, A x ∈ cube 0 (3*n)

private def coord (x : Cell) : Fin 4 → ℤ
  | 0 => -(x.1+x.2.1+x.2.2)
  | 1 => x.1
  | 2 => x.2.1
  | 3 => x.2.2

private def rotate (p : Equiv.Perm (Fin 4)) (x : Cell) : Cell :=
  (coord x (p.symm 1),coord x (p.symm 2),coord x (p.symm 3))

private theorem coord_rotate (p : Equiv.Perm (Fin 4)) (x : Cell) (i : Fin 4) :
    coord (rotate p x) i = coord x (p.symm i) := by
  fin_cases i
  · have e := Equiv.sum_comp p.symm (coord x)
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at e
    change -(coord x (p.symm 1)+coord x (p.symm 2)+coord x (p.symm 3)) = coord x (p.symm 0)
    have z : coord x 0 + coord x 1 + coord x 2 + coord x 3 = 0 := by
      simp [coord]
      ring
    omega
  all_goals rfl

private theorem unrotate (p : Equiv.Perm (Fin 4)) (x : Cell) :
    rotate p.symm (rotate p x) = x := by
  change (coord (rotate p x) (p 1),coord (rotate p x) (p 2),coord (rotate p x) (p 3)) = x
  simp only [coord_rotate, Equiv.symm_apply_apply]
  rfl

private theorem coord_off (i j : Fin 4) :
    coord (off true i) j = (if i = j then 1 else 0) - (if 0 = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem coord_add (x y : Cell) (i : Fin 4) :
    coord (x+y) i = coord x i + coord y i := by
  fin_cases i <;> simp [coord]
  ring

private theorem coord_small (n : ℕ) (x : Cell) (hx : x ∈ cube 0 n) (i : Fin 4) :
    |coord x i| ≤ ((3*n : ℕ) : ℤ) := by
  simp [mem_cube, abs_le] at hx
  fin_cases i <;> simp [coord, abs_le] <;> omega

theorem swap_rotation (i j : Fin 4) : Nonempty (Rotation (Equiv.swap i j)) := by
  let p := Equiv.swap i j
  refine ⟨⟨⟨rotate p, rotate p.symm, unrotate p, unrotate p.symm⟩, ?_, ?_, ?_⟩⟩
  · intro x y
    change rotate p (x+y) = rotate p x + rotate p y
    simp [rotate,coord_add]
  · intro k
    have e (s : Fin 4) :
        coord (rotate p (off true k) + off true (p 0)) s = coord (off true (p k)) s := by
      simp only [coord_add, coord_rotate, coord_off, p.eq_symm_apply]
      ring
    exact Prod.ext (e 1) (Prod.ext (e 2) (e 3))
  · intro n x hx
    change rotate p x ∈ cube 0 (3*n)
    simp only [mem_cube,Prod.fst_zero,Prod.snd_zero,sub_zero]
    exact ⟨coord_small n x hx (p.symm 1),coord_small n x hx (p.symm 2),
      coord_small n x hx (p.symm 3)⟩

end DiamondDimerizationEntropy.PairGraph
