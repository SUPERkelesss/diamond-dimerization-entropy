module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsContinuity.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsLimit
public import DiamondDimerizationEntropy.PairRigidity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

def work (h a : Tilt) := ∑ i, h i * a i

def domain : Set Tilt := {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = 1}

def contacts (h : Tilt) := {x | x ∈ domain ∧
  ∀ k : Tilt, bulkP h + work (k-h) x ≤ bulkP k}

theorem near_of_tendsto (t : Tendsto f U (𝓝 h)) : NearField U f h := by
  intro ε he
  rw [eventually_all]
  intro j
  have a := tendsto_pi_nhds.mp t j
  filter_upwards [(Metric.tendsto_nhds.mp a) ε he] with i hi
  exact le_of_lt (by simpa [Real.dist_eq] using hi)

theorem continuous_bulkP : Continuous bulkP := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have a : NearField (𝓝 h) id h := near_of_tendsto tendsto_id
  filter_upwards [a (ε/8) (by positivity)] with f hf
  rw [Real.dist_eq]
  exact (bulkP_diff hf).trans_lt (by linarith)

theorem pressure_diff (n : ℕ) {f h : Tilt} {ε : ℝ} (near : ∀ i, |f i-h i| ≤ ε) :
    |pressure n f-pressure n h| ≤ 4*ε := by
  unfold pressure
  rw [← sub_div,abs_div,abs_of_pos (vol_pos n),div_le_iff₀ (vol_pos n)]
  exact free_diff _ near

theorem block_diff (d : ℕ) (v : Bits → ℝ) {f h : Tilt} {ε : ℝ} (near : ∀ i, |f i-h i| ≤ ε) :
    |blockCost d f v-blockCost d h v| ≤ 4*ε := by
  unfold blockCost
  rw [← sub_div,abs_div,abs_of_pos (vol_pos d),div_le_iff₀ (vol_pos d)]
  exact local_diff d v near

theorem pressure_move (grow : Tendsto N U atTop) (near : Tendsto f U (𝓝 h)) :
    Tendsto (fun i => pressure (N i) (f i)) U (𝓝 (bulkP h)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [near_of_tendsto near (ε/16) (by positivity),
    Metric.tendsto_nhds.mp ((pressure_limit h).comp grow) (ε/2) (by positivity)] with i hi ti
  have q := pressure_diff (N i) hi
  rw [Real.dist_eq] at ti ⊢
  apply lt_of_le_of_lt (abs_sub_le _ (pressure (N i) h) _)
  change |pressure (N i) h - bulkP h| < _ at ti
  linarith only [q,ti,he]

theorem continuous_block (d : ℕ) (v : Bits → ℝ) : Continuous (fun h => blockCost d h v) := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have a : NearField (𝓝 h) id h := near_of_tendsto tendsto_id
  filter_upwards [a (ε/8) (by positivity)] with f hf
  rw [Real.dist_eq]
  exact (block_diff d v hf).trans_lt (by linarith)

theorem work_limit {X : ι → Tilt} (hf : Tendsto f U (𝓝 h)) (ha : Tendsto X U (𝓝 a)) :
    Tendsto (fun i => work (f i) (X i)) U (𝓝 (work h a)) :=
  tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hf i).mul (tendsto_pi_nhds.mp ha i)

theorem work_sub (h k a : Tilt) : work (h-k) a = work h a - work k a := by
  simp only [work,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem work_diff (h a b : Tilt) : work h (a-b) = work h a - work h b := by
  simp only [work,Pi.sub_apply,mul_sub,sum_sub_distrib]

end

end DiamondDimerizationEntropy.PairGraph
