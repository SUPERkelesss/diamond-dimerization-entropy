module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsGauge.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsEntropy
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset
noncomputable section

def normalizeTilt (h : Tilt) : Tilt := fun i => h i-h 0

theorem gauge (h a : Tilt) (ha : a ∈ domain) :
    bulkP (normalizeTilt h) - work (normalizeTilt h) a = bulkP h - work h a := by
  have e (x : Tilt) (hx : x ∈ domain) :
      work (normalizeTilt h) x = work h x - h 0 * 1 := by
    simp only [work,normalizeTilt,sub_mul,sum_sub_distrib,← mul_sum,hx.2]
  obtain ⟨x,hx⟩ := contact_exists h
  obtain ⟨y,hy⟩ := contact_exists (normalizeTilt h)
  have lo := hx.2 (normalizeTilt h)
  have hi := hy.2 h
  rw [work_sub,e x hx.1] at lo
  rw [work_sub,e y hy.1] at hi
  rw [e a ha]
  linarith only [lo,hi]

theorem gauge_bound (h a : Tilt) (ha : a ∈ domain) {δ : ℝ} (hd : 0 < δ)
    (bound : ∀ i, δ ≤ a i ∧ a i+δ ≤ 1) (i : Fin 4) :
    δ*|normalizeTilt h i| ≤ bulkP h - work h a := by
  have estimate (j k : Fin 4) : δ*(h j-h k) ≤ bulkP h - work h a := by
    let b : Tilt := fun s => a s + (if s=j then δ else 0) - (if s=k then δ else 0)
    have hb : b ∈ domain := by
      constructor
      · intro s
        unfold b
        split_ifs <;> constructor <;> linarith only [hd,(bound s).1,(bound s).2]
      · simp [b,sum_sub_distrib,sum_add_distrib,ha.2]
    have e := support_zero h b hb
    simp only [work,b,mul_sub,mul_add,mul_ite,mul_zero,sum_sub_distrib,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true] at e
    unfold work
    linarith only [e]
  unfold normalizeTilt
  rcases le_total 0 (h i-h 0) with hp|hp
  · rw [abs_of_nonneg hp]
    exact estimate i 0
  · rw [abs_of_nonpos hp,neg_sub]
    exact estimate 0 i

end
end DiamondDimerizationEntropy.PairGraph
