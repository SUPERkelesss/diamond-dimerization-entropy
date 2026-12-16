module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsFreeze.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsFaceLaw
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Filter Topology
noncomputable section

def boost (h : Tilt) (t : ℝ) : Tilt := fun i => h i + if i = 3 then -t else 0

theorem boost_work (h : Tilt) (t : ℝ) (x : Tilt) :
    work (boost h t) x = work h x - t*x 3 := by
  simp [work,boost,add_mul,ite_mul,sum_add_distrib,sub_eq_add_neg]

theorem freeze (h : Tilt) :
    Tendsto (fun t => bulkP (boost h t)) atTop (𝓝 (faceScore h)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨x,hx,e⟩ := winner_exists h
    refine Eventually.of_forall fun t => hb.trans_le ?_
    have low := free_bound (boost h t) x hx.1
    rw [boost_work,hx.2] at low
    linarith only [low,e]
  intro b hb
  let S := domain ∩ {x | b ≤ entropy x + work h x}
  have c : Continuous (work h) := by unfold work; fun_prop
  have cs : IsCompact S := by
    have u : ContinuousOn (fun x => entropy x + work h x) domain :=
      entropy_continuous.add c.continuousOn
    exact compact_domain.of_isClosed_subset
      (u.preimage_isClosed_of_isClosed compact_domain.isClosed isClosed_Ici)
      Set.inter_subset_left
  have aux (t : ℝ) (ht : 0 ≤ t) (bad : b ≤ bulkP (boost h t)) :
      ∃ x ∈ S, t*x 3 ≤ bulkP h - b := by
    obtain ⟨x,hx⟩ := contact_exists (boost h t)
    have e := (contact_iff hx.1).mp hx
    rw [boost_work] at e
    refine ⟨x,⟨hx.1,?_⟩,?_⟩
    · change b ≤ entropy x + work h x
      linarith only [bad,e,mul_nonneg ht (hx.1.1 3).1]
    · linarith only [bad,e,free_bound h x hx.1]
  by_cases ne : S.Nonempty
  · obtain ⟨y,hy,maximal⟩ := cs.exists_isMinOn ne (continuous_apply 3).continuousOn
    have pos : 0 < y 3 := by
      exact lt_of_le_of_ne (hy.1.1 3).1 fun e =>
        hb.not_ge (le_trans hy.2 (face_bound h ⟨hy.1,e.symm⟩))
    filter_upwards [eventually_ge_atTop (0:ℝ),
      eventually_gt_atTop ((bulkP h-b)/y 3)] with t ht lt
    by_contra! bad
    obtain ⟨x,hx,le⟩ := aux t ht bad
    exact ((div_lt_iff₀ pos).mp lt).not_ge
      ((mul_le_mul_of_nonneg_left (maximal hx) ht).trans le)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    by_contra! bad
    obtain ⟨x,hx,_⟩ := aux t ht bad
    exact ne ⟨x,hx⟩

end
end DiamondDimerizationEntropy.PairGraph
