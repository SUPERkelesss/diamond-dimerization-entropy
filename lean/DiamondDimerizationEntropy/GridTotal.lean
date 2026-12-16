module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridTotal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridSlab
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset
noncomputable section

def planeTotal (q : Cell → ℝ) (R : ℕ) (o : Cell) := ∑ x ∈ plane o R, q x

private theorem plane_add (o x : Cell) (R : ℕ) : o+x ∈ plane o R ↔ x ∈ plane 0 R := by
  simp only [plane,box,mem_product,mem_Icc,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add]
  omega

theorem shift_plane (q : Cell → ℝ) (R : ℕ) (o : Cell) :
    planeTotal q R o = ∑ x ∈ plane 0 R, q (o+x) := by
  symm
  unfold planeTotal
  apply sum_bij (fun x _ => o+x)
  · exact fun x hx => (plane_add o x R).mpr hx
  · exact fun _ _ _ _ h => add_left_cancel h
  · intro y hy
    exact ⟨y-o,(plane_add o _ R).mp (by simpa using hy),add_sub_cancel _ _⟩
  · exact fun _ _ => rfl

theorem plane_upper {D S : Finset Cell} {R : ℕ} (inside : ∀ o ∈ S, plane o R ⊆ D)
    (q : Cell → ℝ) (b : ∀ x ∈ D, 0 ≤ q x) :
    (∑ o ∈ S, planeTotal q R o) ≤ (2*(R:ℝ)+1)^2 * ∑ x ∈ D, q x := by
  simp only [shift_plane]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ plane 0 R, ∑ x ∈ D, q x := by
      refine sum_le_sum fun x hx => ?_
      have sub : S.image (fun o => o+x) ⊆ D := by
        intro y hy
        obtain ⟨o,ho,rfl⟩ := mem_image.mp hy
        exact inside o ho ((plane_add o x R).mpr hx)
      rw [← sum_image (f := q) (g := fun o => o+x) (fun _ _ _ _ e => add_right_cancel e)]
      exact sum_le_sum_of_subset_of_nonneg sub (fun y hy _ => b y hy)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_plane]; push_cast; rfl

theorem plane_lower {D S : Finset Cell} {R : ℕ} (inside : ∀ o ∈ S, plane o R ⊆ D)
    (q : Cell → ℝ) (b : ∀ x ∈ D, q x ≤ 1) :
    (2*(R:ℝ)+1)^2 * ((∑ x ∈ D, q x) - ((D.card:ℝ)-S.card)) ≤
      ∑ o ∈ S, planeTotal q R o := by
  have h := plane_upper inside (fun x => 1-q x) (fun x hx => sub_nonneg.mpr (b x hx))
  simp only [planeTotal,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_plane] at h ⊢
  push_cast at h
  linarith only [h]

end
end DiamondDimerizationEntropy.Grid3
