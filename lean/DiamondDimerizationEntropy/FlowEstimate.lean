module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowEstimate.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowBoundary
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  (l r : E → V) {b : V → ℝ} {lo hi h : E → ℝ} {δ k : ℝ}

private theorem count_edges (t : ℝ) (A : Finset E) :
    t * (A.card : ℝ) = ∑ e, if e ∈ A then t else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem test_margin (A : Finset E) (S : Finset V) (low : lo ≤ h) (high : h ≤ hi)
    (good : ∀ e ∈ A, lo e + δ ≤ h e ∧ h e + δ ≤ hi e) :
    δ * ((border l r S ∩ A).card : ℝ) + (∑ v ∈ S, (div l r h v-b v)) ≤
      test l r b lo hi S := by
  rw [test_split l r _ _ _ h,count_edges]
  refine add_le_add_left (sum_le_sum fun e _ => ?_) _
  by_cases he : e ∈ A
  · obtain ⟨hl,hu⟩ := good e he
    by_cases x : l e ∈ S <;> by_cases y : r e ∈ S <;>
      simp [edgeMax,incidence,he,x,y] <;> linarith
  · simp only [mem_inter,he,and_false,ite_false]
    simpa only [zero_mul] using edge_margin l r (δ := 0) (e := e) (lo := lo) (hi := hi)
      (f := h) (by simpa using low e) (by simpa using high e) S

theorem test_crude (d : div l r h = b) (hp : 0 < δ) (A : Finset E) (S : Finset V)
    (good : ∀ e ∈ A, lo e + δ ≤ h e ∧ h e + δ ≤ hi e)
    (outside : ∀ e ∉ A, lo e ≤ hi e ∧ h e ≤ hi e+k*δ ∧ lo e ≤ h e+k*δ)
    (hk : 0 ≤ k) (bad : test l r b lo hi S < 0) :
    ((border l r S).card : ℝ) ≤ (k+1)*(Aᶜ.card : ℝ) := by
  have bound : δ * ((border l r S).card : ℝ) - ((k+1)*δ) * (Aᶜ.card : ℝ) ≤
      test l r b lo hi S := by
    rw [test_at l r d,count_edges,count_edges,← sum_sub_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases he : e ∈ A
    · obtain ⟨hl,hu⟩ := good e he
      by_cases x : l e ∈ S <;> by_cases y : r e ∈ S <;>
        simp [edgeMax,incidence,he,x,y] <;> linarith
    · obtain ⟨_,hu,hl⟩ := outside e he
      by_cases x : l e ∈ S <;> by_cases y : r e ∈ S <;>
        simp [edgeMax,incidence,he,x,y] <;> linarith [mul_nonneg hk hp.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [bound,bad]

end DiamondDimerizationEntropy.FlowHall
