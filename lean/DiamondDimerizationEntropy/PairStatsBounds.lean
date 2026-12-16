module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairStatsBounds.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairStats
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce

theorem late_bound (D : Finset Cell) (f g : Tilt) {L n : ℕ} (le : L < 2*n)
    {ε : ℝ} (h : seenRate D f g (2*n) - seenRate D f g (L+1) ≤ ε) :
    mean D f g (fun z => ∑ x ∈ D, late D (routes D z) L n x) ≤ ε*D.card := by
  rcases D.eq_empty_or_nonempty with rfl | ne
  · simp only [sum_empty,mean_const,card_empty,Nat.cast_zero,mul_zero,le_refl]
  unfold seenRate at h
  rw [← sub_div,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ) < D.card)] at h
  simp only [late_seen D _ le,sum_sub_distrib,mean_sub]
  exact h

theorem bad_bound (D : Finset Cell) (f g : Tilt) (n : ℕ) {ε : ℝ} (he : 0 < ε)
    (h : powerRate D f g n - powerRate D f g (2*n) ≤ ε^2) :
    mean D f g (fun z => ∑ x ∈ D, PairGraph.defect D (routes D z) n x) ≤
      2*ε*D.card := by
  rcases D.eq_empty_or_nonempty with rfl | ne
  · simp only [sum_empty,mean_const,card_empty,Nat.cast_zero,mul_zero,le_refl]
  unfold powerRate at h
  rw [← sub_div,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ) < D.card)] at h
  refine (mean_mono D f g (fun z => defect_total D (routes D z) n he)).trans ?_
  simp only [div_eq_inv_mul,mean_add,mean_const,mean_mul,mean_sub]
  rw [← div_eq_inv_mul,← le_sub_iff_add_le',div_le_iff₀ he]
  linarith only [h]

end DiamondDimerizationEntropy.PairGraph
