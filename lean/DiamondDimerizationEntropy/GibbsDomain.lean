module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsDomain.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsContinuity
public import DiamondDimerizationEntropy.GibbsGradient
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Filter Topology

theorem slope_mem (n : ℕ) (h : Tilt) : slope n h ∈ domain :=
  ⟨slope_range n h, slope_sum n h⟩

theorem compact_domain : IsCompact domain := by
  have e : domain = (Set.univ.pi fun _ : Fin 4 => Set.Icc (0:ℝ) 1) ∩
      {x : Tilt | ∑ i, x i = 1} := by
    ext x
    exact ⟨fun hx => ⟨fun i _ => hx.1 i, hx.2⟩,
      fun hx => ⟨fun i => hx.1 i (Set.mem_univ i), hx.2⟩⟩
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem compact_contacts (h : Tilt) : IsCompact (contacts h) := by
  apply compact_domain.inter_right (t := {x | ∀ k : Tilt, bulkP h + work (k-h) x ≤ bulkP k})
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le (continuous_const.add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))) continuous_const

theorem contact_limit {ι : Type} {U : Filter ι} [U.NeBot] {N : ι → ℕ} {f : ι → Tilt}
    {a h : Tilt} (grow : Tendsto N U atTop) (hf : Tendsto f U (𝓝 h))
    (ha : Tendsto (fun i => slope (N i) (f i)) U (𝓝 a)) : a ∈ contacts h := by
  refine ⟨compact_domain.isClosed.mem_of_tendsto ha (Eventually.of_forall fun _ => slope_mem _ _),
    fun k => ?_⟩
  have hk : Tendsto (fun _ : ι => k) U (𝓝 k) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ((pressure_move grow hf).add (work_limit (hk.sub hf) ha))
    (pressure_move grow hk) (Eventually.of_forall fun i => pressure_support (N i) (f i) k)

theorem contact_exists (h : Tilt) : (contacts h).Nonempty := by
  obtain ⟨a, _, s, hs, ha⟩ := compact_domain.tendsto_subseq (fun n => slope_mem n h)
  exact ⟨a, contact_limit (f := fun _ => h) hs.tendsto_atTop tendsto_const_nhds ha⟩

end DiamondDimerizationEntropy.PairGraph
