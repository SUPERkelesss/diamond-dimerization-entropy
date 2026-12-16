module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridSlab.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube
public import DiamondDimerizationEntropy.GridPad
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

def plane (o : Cell) (R : ℕ) : Finset Cell :=
  box (o.1-R,o.2.1-R,o.2.2) (o.1+R,o.2.1+R,o.2.2)

def slab (o : Cell) (R H : ℕ) : Finset Cell :=
  box (o.1-R,o.2.1-R,o.2.2-H+1) (o.1+R,o.2.1+R,o.2.2)

def lower (o : Cell) (H : ℕ) : Cell := (o.1,o.2.1,o.2.2-H)

private theorem width (a : ℤ) (R : ℕ) : (Icc (a-R) (a+R)).card = 2*R+1 := by
  rw [Int.card_Icc]
  omega

private theorem height (a : ℤ) (H : ℕ) : (Icc (a-H+1) a).card = H := by
  rw [Int.card_Icc]
  omega

theorem card_plane (o : Cell) (R : ℕ) : (plane o R).card = (2*R+1)^2 := by
  simp only [plane,box,card_product,width,Icc_self,card_singleton,mul_one,sq]

theorem card_slab (o : Cell) (R H : ℕ) : (slab o R H).card = (2*R+1)^2*H := by
  simp only [slab,box,card_product,width,height,sq,Nat.mul_assoc]

theorem plane_side (o : Cell) (R H : ℕ) (d : Cell) (hd : d = e1 ∨ d = e2) :
    (side (slab o R H) d).card ≤ (2*R+1)*H := by
  rcases hd with rfl|rfl
  · have sub : side (slab o R H) e1 ⊆ {o.1+R} ×ˢ Icc (o.2.1-R) (o.2.1+R) ×ˢ
        Icc (o.2.2-H+1) o.2.2 := by
      intro p hp
      simp only [side,slab,box,e1,mem_filter,mem_product,mem_Icc,mem_singleton,
        Prod.fst_add,Prod.snd_add,add_zero] at hp ⊢
      omega
    simpa only [card_product,card_singleton,width,height,one_mul] using card_le_card sub
  · have sub : side (slab o R H) e2 ⊆ Icc (o.1-R) (o.1+R) ×ˢ {o.2.1+R} ×ˢ
        Icc (o.2.2-H+1) o.2.2 := by
      intro p hp
      simp only [side,slab,box,e2,mem_filter,mem_product,mem_Icc,mem_singleton,
        Prod.fst_add,Prod.snd_add,add_zero] at hp ⊢
      omega
    simpa only [card_product,card_singleton,width,height,one_mul] using card_le_card sub

private theorem column (a : ℤ) (H : ℕ) (f : ℤ → ℝ) :
    (∑ z ∈ Icc (a-H+1) a, (f z - f (z-1))) = f a - f (a-H) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have eq : Icc (a-↑(H+1 : ℕ)+1) a = insert (a-H) (Icc (a-H+1) a) := by
      ext z
      simp only [mem_Icc,mem_insert]
      omega
    rw [eq,sum_insert (by rw [mem_Icc]; omega),ih,
      show a-↑(H+1 : ℕ) = a-H-1 by omega]
    ring

theorem vertical_sum (o : Cell) (R H : ℕ) (q : Cell → ℝ) :
    (∑ x ∈ slab o R H, (q x - q (x-e3))) =
      (∑ x ∈ plane o R, q x) - ∑ x ∈ plane (lower o H) R, q x := by
  simp only [slab,plane,lower,box,Icc_self,sum_product,sum_singleton,← sum_sub_distrib,
    e3,Prod.mk_sub_mk,sub_zero]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact column o.2.2 H (fun z => q (x,y,z))

end DiamondDimerizationEntropy.Grid3
