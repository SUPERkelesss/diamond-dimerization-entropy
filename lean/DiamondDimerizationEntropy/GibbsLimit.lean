module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsLimit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsAverage
public import DiamondDimerizationEntropy.GibbsBounds
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology
noncomputable section

def bulkP (h : Tilt) := ⨅ n : ℕ, pressure n h

theorem pressure_ge (n : ℕ) (h : Tilt) : bulkP h ≤ pressure n h := by
  refine ciInf_le (f := fun j => pressure j h) ⟨-4*cost h,?_⟩ n
  rintro _ ⟨j,rfl⟩
  change -4*cost h ≤ pressure j h
  rw [pressure,le_div_iff₀ (vol_pos j),vol]
  rw [mul_right_comm]
  exact free_lower (cube 0 j) h

theorem pressure_limit (h : Tilt) :
    Tendsto (fun n => pressure n h) atTop (𝓝 (bulkP h)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => .of_forall fun n => ha.trans_le (pressure_ge n h),?_⟩
  intro t ht
  obtain ⟨d,hd⟩ : ∃ d, pressure d h < t := by
    by_contra! hn
    exact ht.not_ge (le_ciInf hn)
  have collar : Tendsto (fun n => vol (n-d) / vol n) atTop (𝓝 1) := small_collar d
  have lim := ((collar.mul_const (pressure d h)).add
    ((tendsto_const_nhds (x := (1:ℝ)) |>.sub collar).mul_const (weightLoss h))).add
    (edge_excess.mul_const (Real.log 2))
  rw [one_mul,sub_self,zero_mul,add_zero,zero_mul,add_zero] at lim
  filter_upwards [eventually_ge_atTop d,lim.eventually (gt_mem_nhds hd)] with n hn hnt
  have upper := average_log n d hn h (fun _ => 0)
  simp only [expectation,mul_zero,sum_const_zero,zero_div,add_zero] at upper
  have eq : blockCost d h (fun _ => 0) = pressure d h := by
    simp only [blockCost,localLog,pressure,freeLog,part,add_zero]
  rw [eq] at upper
  exact upper.trans_lt hnt

theorem bulkP_diff {f h : Tilt} {ε : ℝ} (near : ∀ i, |f i-h i| ≤ ε) :
    |bulkP f-bulkP h| ≤ 4*ε := by
  refine le_of_tendsto_of_tendsto' ((pressure_limit f).sub (pressure_limit h)).abs
    tendsto_const_nhds fun n => ?_
  simp only [pressure,← sub_div,abs_div,abs_of_pos (vol_pos n)]
  exact (div_le_iff₀ (vol_pos n)).mpr (free_diff (cube 0 n) near)

end
end DiamondDimerizationEntropy.PairGraph
