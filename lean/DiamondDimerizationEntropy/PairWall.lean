module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairWall.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridDivergence
public import DiamondDimerizationEntropy.PairVertical
public import DiamondDimerizationEntropy.PairFluxLaw
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail Finset

theorem wall (D : Finset Cell) {q : Double} {d : Labels} (r : Routing diamond D q d)
    (o : Cell) {R H n : ℕ} (hn : 0 < n) (hR : H ≤ R) (sub : slab o R H ⊆ D)
    (off : ∀ x ∈ plane (lower o H) (R-H), q (x,3) ≠ 1) :
    |∑ x ∈ plane o R, flux diamond D r n (x,3)| ≤
      (2*(R:ℝ)+1)^2*H*(8/(n:ℝ)) + 8*(2*(R:ℝ)+1)*H := by
  let F := flux diamond D r n
  have law (x : Cell) (hx : x ∈ slab o R H) :
      |(∑ i, F (x,i)) - ∑ i, F (src diamond i x,i)| ≤ 8/(n:ℝ) := by
    rw [show 8/(n:ℝ) = 4*(2/(n:ℝ)) by ring]
    exact cell_flux diamond D r (smooth (turn diamond D r) (rise q) n) (by positivity)
      (flux_rev diamond D r n) (flux_off diamond D r n)
      (blur_next _ _ (rise_bound q) hn) x (sub hx)
  have top := top_flux o R H F (flux_bound diamond D r n) law
  let A := plane (lower o H) R
  let B := plane (lower o H) (R-H)
  have inc : B ⊆ A := by
    intro x hx
    simp only [B,A,plane,box,mem_product,mem_Icc] at hx ⊢
    omega
  have count : ((A \ B).card : ℝ) ≤ 4*(2*(R:ℝ)+1)*H := by
    rw [card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)]
    unfold A B
    rw [card_plane,card_plane]
    push_cast [Nat.cast_sub hR]
    linarith only [sq_nonneg (H:ℝ)]
  have low : |∑ x ∈ A, F (x,3)| ≤ 4*(2*(R:ℝ)+1)*H := by
    have zero : (∑ x ∈ B, F (x,3)) = 0 :=
      sum_eq_zero fun x hx => flux_off diamond D r n _ (off x hx)
    rw [← sum_sdiff inc,zero,add_zero]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ =>
      flux_bound diamond D r n (x,3)).trans (by simpa using count))
  have le := abs_sub_le (∑ x ∈ plane o R, F (x,3)) (∑ x ∈ A, F (x,3)) 0
  rw [sub_zero,sub_zero] at le
  exact le.trans ((add_le_add top low).trans_eq (by ring))

end DiamondDimerizationEntropy.PairGraph
