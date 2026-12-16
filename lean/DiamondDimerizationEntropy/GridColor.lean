module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridColor.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

def residue (r : ℕ) (x : ℤ) : Fin (2*r+1) :=
  ⟨(x % (2*(r:ℤ)+1)).toNat,by
    have := Int.emod_lt_of_pos x (show 0 < 2*(r:ℤ)+1 by omega)
    omega⟩

def hue (r : ℕ) (x : Cell) : Fin (2*r+1) × Fin (2*r+1) × Fin (2*r+1) :=
  (residue r x.1,residue r x.2.1,residue r x.2.2)

private theorem residue_eq {r : ℕ} {x y z : ℤ} (eq : residue r x = residue r y)
    (hx : |z-x| ≤ r) (hy : |z-y| ≤ r) : x = y := by
  have hp : 2*(r:ℤ)+1 ≠ 0 := by omega
  have hg := congrArg Fin.val eq
  simp only [residue] at hg
  have mx := Int.emod_nonneg x hp
  have my := Int.emod_nonneg y hp
  have h : x ≡ y [ZMOD 2*(r:ℤ)+1] := by unfold Int.ModEq; omega
  rw [abs_le] at hx hy
  rcases lt_trichotomy x y with e | e | e
  · have := Int.le_of_dvd (sub_pos.mpr e) h.dvd
    omega
  · exact e
  · have := Int.le_of_dvd (sub_pos.mpr e) h.symm.dvd
    omega

theorem hue_far {r : ℕ} {x y : Cell} (eq : hue r x = hue r y) (ne : x ≠ y) :
    Disjoint (cube x r) (cube y r) := by
  apply disjoint_left.mpr
  intro z hx hy
  rw [mem_cube] at hx hy
  simp only [hue, Prod.mk.injEq] at eq
  exact ne (Prod.ext (residue_eq eq.1 hx.1 hy.1)
    (Prod.ext (residue_eq eq.2.1 hx.2.1 hy.2.1) (residue_eq eq.2.2 hx.2.2 hy.2.2)))

theorem hue_sum (r : ℕ) (S : Finset Cell) (g : Cell → ℝ) {B : ℝ}
    (h : ∀ T : Finset Cell, T ⊆ S → (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      Disjoint (cube x r) (cube y r)) → ∑ x ∈ T, g x ≤ B) :
    ∑ x ∈ S, g x ≤ (2*(r:ℝ)+1)^3*B := by
  let C := Fin (2*r+1) × Fin (2*r+1) × Fin (2*r+1)
  calc
    _ = ∑ i : C, ∑ x ∈ S.filter (fun x => hue r x = i), g x :=
      (sum_fiberwise_of_maps_to (f := g) (g := hue r) (fun _ _ => mem_univ _)).symm
    _ ≤ ∑ _ : C, B := by
      refine sum_le_sum fun i _ => h _ (filter_subset _ S) ?_
      intro x hx y hy ne
      exact hue_far ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) ne
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp only [C,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Nat.cast_ofNat]
      ring

end DiamondDimerizationEntropy.Grid3
