module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsWindowLimit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsDemand
public import DiamondDimerizationEntropy.GibbsWindow
public import DiamondDimerizationEntropy.GibbsContinuity
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology

theorem window_diff {N d : ℕ} (hn : d ≤ N) (h : Tilt) (i : Fin 4) :
    |windowSlope N d h i - slope N h i| ≤ 1 - vol (N-d)/vol N := by
  have den (X : Table diamond (cube 0 N)) : 0 ≤ density diamond (cube 0 N) h X :=
    div_nonneg (Real.exp_pos _).le (part_pos _ _ _).le
  have eq : slope N h i = expectation diamond (cube 0 N) h (totalAt (cube 0 N) i) / vol N := rfl
  rw [windowSlope,eq,← sub_div,abs_div,abs_of_pos (vol_pos N),
    div_le_iff₀ (vol_pos N),sub_mul,one_mul,div_mul_cancel₀ _ (vol_pos N).ne']
  unfold expectation
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun X => density diamond (cube 0 N) h X * (vol N - vol (N-d))) fun X _ => ?_).trans_eq ?_)
  · rw [← mul_sum,← mul_sub,abs_mul,abs_of_nonneg (den X)]
    exact mul_le_mul_of_nonneg_left (window_mean hn X.val i) (den X)
  · rw [← sum_mul,sum_density,one_mul]

theorem window_move {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {a : Tilt}
    (grow : Tendsto N U atTop) (ha : Tendsto (fun i => slope (N i) (f i)) U (𝓝 a))
    (d : ℕ) : Tendsto (fun i => windowSlope (N i) d (f i)) U (𝓝 a) := by
  have collar : Tendsto (fun i => vol (N i-d)/vol (N i)) U (𝓝 1) := (small_collar d).comp grow
  apply tendsto_pi_nhds.mpr
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [grow.eventually (eventually_ge_atTop d),
    Metric.tendsto_nhds.mp collar (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ha j) (ε/2) (by positivity)] with i hi hc hs
  rw [Real.dist_eq] at hc hs ⊢
  refine (abs_sub_le _ (slope (N i) (f i) j) _).trans_lt ?_
  linarith only [window_diff hi (f i) j,(abs_lt.mp hc).1,hs]

end DiamondDimerizationEntropy.PairGraph
