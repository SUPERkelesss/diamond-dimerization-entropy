module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridDivergence.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridSlab
public import DiamondDimerizationEntropy.GridMove
public import DiamondDimerizationEntropy.GridErase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3

theorem top_flux (o : Cell) (R H : ℕ) (F : Wire → ℝ) {ε : ℝ} (b : ∀ e, |F e| ≤ 1)
    (law : ∀ x ∈ slab o R H, |(∑ i, F (x,i)) - ∑ i, F (src diamond i x,i)| ≤ ε) :
    |(∑ x ∈ plane o R, F (x,3)) - ∑ x ∈ plane (lower o H) R, F (x,3)| ≤
      (2*(R:ℝ)+1)^2*H*ε + 4*(2*(R:ℝ)+1)*H := by
  let S := slab o R H
  let δ := fun x : Cell => (∑ i, F (x,i)) - ∑ i, F (src diamond i x,i)
  let shift := fun (d : Cell) (i : Fin 4) (x : Cell) => F (x-d,i) - F (x,i)
  have err : |∑ x ∈ S, δ x| ≤ (2*(R:ℝ)+1)^2*H*ε := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum law).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_slab]
    push_cast
    rfl
  have hor (d : Cell) (hd : d = e1 ∨ d = e2) (i : Fin 4) :
      |∑ x ∈ S, shift d i x| ≤ 2*((2*(R:ℝ)+1)*H) := by
    have bd := move_bound S (-d) (fun x => F (x,i)) (fun x => b _)
    rw [side_neg,mul_one] at bd
    simp only [shift,sub_eq_add_neg, sum_add_distrib, sum_neg_distrib]
    refine bd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact_mod_cast plane_side o R H d hd
  have eq (x : Cell) : F (x,3) - F (x-e3,3) = δ x + shift e1 1 x + shift e2 2 x := by
    simp only [δ,shift,Fin.sum_univ_four,src,diamond,off,ite_true,sub_zero]
    ring
  rw [← vertical_sum o R H (fun x => F (x,3))]
  simp only [eq,sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add err (hor e1 (.inl rfl) 1))) (hor e2 (.inr rfl) 2)).trans_eq ?_)
  ring

end DiamondDimerizationEntropy.GridIce
