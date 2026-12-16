module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsSaturated.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsLocked

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology Real
noncomputable section

def frozen (n : ℕ) (h : Tilt) := Real.log (lockSum (cube 0 n) h) / vol n

theorem face_le (n : ℕ) (h : Tilt) : faceScore h ≤ frozen n h :=
  le_of_tendsto_of_tendsto (freeze h) (boost_limit n h)
    (Eventually.of_forall fun t => pressure_ge n (boost h t))

theorem frozen_le (n : ℕ) (h : Tilt) (t : ℝ) :
    frozen n h ≤ pressure n (boost h t) := by
  let D := cube 0 n
  have b : lockSum D h ≤ part diamond D (boost h t) := by
    unfold lockSum part
    refine sum_le_sum fun X _ => ?_
    split
    next l =>
      have eq : energy D (boost h t) X.val = energy D h X.val := by
        simp only [energy,boost,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
          mem_univ,ite_true]
        apply add_eq_left.mpr
        exact sum_eq_zero fun x hx => by simp [flow,l x hx]
      rw [eq]
    next => exact (exp_pos _).le
  exact div_le_div_of_nonneg_right (log_le_log (lock_pos D h) b) (vol_pos n).le

theorem frozen_limit (h : Tilt) :
    Tendsto (fun n => frozen n h) atTop (𝓝 (faceScore h)) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (face_le n h),?_⟩
  intro b hb
  obtain ⟨t,ht⟩ := ((freeze h).eventually (gt_mem_nhds hb)).exists
  filter_upwards [(pressure_limit (boost h t)).eventually
    (gt_mem_nhds ht)] with n hn
  exact (frozen_le n h t).trans_lt hn

end
end DiamondDimerizationEntropy.PairGraph
