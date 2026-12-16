module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsRegion.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsAverage
public import DiamondDimerizationEntropy.GibbsLimit
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

theorem region_bound (D S : Finset Cell) (d : ℕ) (sub : ∀ o ∈ S, cube o d ⊆ D)
    (h : Tilt) : freeLog D h ≤ S.card * pressure d h +
      ((D.card:ℝ)-S.card)*weightLoss h + (((edges diamond D).card:ℝ)-4*D.card)*Real.log 2 := by
  let A := D.card*cost h + (edges diamond D).card*Real.log 2 - freeLog D h
  let B := freeLog (cube 0 d) h - vol d * weightLoss h
  have bound : 0 ≤ vol d * A + S.card*B := by
    rw [show vol d = (2*(d:ℝ)+1)^3 by rw [vol,card_cube]; push_cast; rfl]
    have zero : (0:ℝ) = ∑ _ ∈ S, (0:ℝ) := by simp
    rw [zero]
    refine hue_linear d S (fun _ => 0) A B ?_
    intro T ht dis
    have inner : ∀ o ∈ T, cube o d ⊆ D := fun o ho => sub o (ht ho)
    have e := block_log inner dis h (fun _ => 0)
    rw [spare_cast inner dis] at e
    have eq : localLog d h (fun _ => 0) = freeLog (cube 0 d) h := by
      simp only [localLog,freeLog,part,add_zero]
    simp only [expectation,mul_zero,sum_const_zero,add_zero,eq] at e
    rw [sum_const_zero]
    unfold A B weightLoss vol
    linarith only [e]
  apply le_of_mul_le_mul_right _ (vol_pos d)
  rw [add_mul,add_mul,mul_assoc (S.card:ℝ),pressure,div_mul_cancel₀ _ (vol_pos d).ne']
  unfold A B weightLoss at *
  linarith only [bound]

theorem region_edges (D E : Finset Cell) (inE : D ⊆ E)
    (sub : ∀ o ∈ D, cube o 1 ⊆ E) : ((edges diamond D).card:ℝ) ≤ 4*(E.card:ℝ) := by
  have incl : edges diamond D ⊆ E ×ˢ (univ : Finset (Fin 4)) := by
    intro e he
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rcases (mem_edges diamond D e).mp he with left | right
    · exact inE left
    · exact sub _ right (symm_mem_cube (dst_mem diamond _ _))
  have bound := card_le_card incl
  rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at bound
  exact_mod_cast bound

end DiamondDimerizationEntropy.PairGraph
