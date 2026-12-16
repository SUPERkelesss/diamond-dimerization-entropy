module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsExcess.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsPacking
public import DiamondDimerizationEntropy.PairShell
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology

private theorem edges_ge {S D : Finset Cell} (h : S ⊆ D) :
    4*S.card ≤ (edges diamond D).card := by
  have sub : S ×ˢ (univ : Finset (Fin 4)) ⊆ edges diamond D :=
    fun e he => (mem_edges diamond D e).mpr (.inl (h (mem_product.mp he).1))
  simpa only [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] using card_le_card sub

theorem spare_cast {D T : Finset Cell} {d : ℕ} (sub : ∀ o ∈ T, cube o d ⊆ D)
    (dis : ∀ o ∈ T, ∀ p ∈ T, o ≠ p → Disjoint (cube o d) (cube p d)) :
    ((spare D d T).card:ℝ) =
      (edges diamond D).card - 4*T.card*((cube 0 d).card:ℝ) := by
  have le := edges_ge (covered_sub sub)
  rw [covered_card dis] at le
  rw [spare_card sub dis,Nat.cast_sub le,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

theorem edge_excess : Tendsto (fun n : ℕ =>
    (((edges diamond (cube 0 n)).card:ℝ) - 4*(cube 0 n).card) / (cube 0 n).card)
    atTop (𝓝 0) := by
  have lim := excess_limit.const_mul (4:ℝ)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro n
    have low := edges_ge (D := cube 0 n) (Finset.Subset.refl _)
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast low)) (Nat.cast_nonneg _)
  · intro n
    have high := darts_box diamond n
    simp only [darts,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at high
    dsimp only
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [high]

end DiamondDimerizationEntropy.PairGraph
