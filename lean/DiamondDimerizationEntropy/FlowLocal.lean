module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowLocal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowBoundary

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

variable {V E : Type} [Fintype E] [DecidableEq V] (l r : E → V)

theorem touch_card (D : Finset V) (k : ℕ) (deg : ∀ v ∈ D, (touch l r {v}).card ≤ k) :
    (touch l r D).card ≤ k * D.card := by
  classical
  calc
    (touch l r D).card ≤ (D.biUnion fun v => touch l r {v}).card := by
      apply card_le_card
      intro e he
      apply mem_biUnion.mpr
      rcases (mem_touch l r).mp he with h | h
      · exact ⟨l e,h,by simp⟩
      · exact ⟨r e,h,by simp⟩
    _ ≤ ∑ v ∈ D, (touch l r {v}).card := card_biUnion_le
    _ ≤ ∑ _v ∈ D, k := sum_le_sum deg
    _ = k * D.card := by rw [sum_const,smul_eq_mul,mul_comm]

theorem trimming {b : V → ℝ} (lo hi x : E → ℝ) (d : div l r x = b) (D : Finset V)
    (out : ∀ e, l e ∉ D ∨ r e ∉ D → lo e = x e ∧ hi e = x e) (S : Finset V) :
    test l r b lo hi (S ∩ D) = test l r b lo hi S := by
  rw [test_at l r d,test_at l r d]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : l e ∉ D ∨ r e ∉ D
  · obtain ⟨hl,hu⟩ := out e he
    have zero (T : Finset V) : edgeMax l r lo hi T e - incidence l r T e * x e = 0 := by
      by_cases a : l e ∈ T <;> by_cases b : r e ∈ T <;>
        simp [edgeMax,incidence,a,b,hl,hu]
    rw [zero,zero]
  · have hl : l e ∈ D := Classical.byContradiction fun h => he (.inl h)
    have hr : r e ∈ D := Classical.byContradiction fun h => he (.inr h)
    simp [edgeMax,incidence,hl,hr]

end DiamondDimerizationEntropy.FlowHall
