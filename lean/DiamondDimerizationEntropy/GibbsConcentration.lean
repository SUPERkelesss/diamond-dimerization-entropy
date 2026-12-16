module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsConcentration.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsWindowLimit
public import DiamondDimerizationEntropy.GibbsScatter
public import DiamondDimerizationEntropy.GibbsRay

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

theorem demand_limit (grow : Tendsto N U atTop) (near : Tendsto f U (𝓝 h))
    (d : ℕ) (v : Bits → ℝ) {B : ℝ} (le : blockCost d h v - bulkP h < B) :
    ∀ᶠ i in U, demand (N i) d (f i) v ≤ B := by
  have quota : Tendsto (fun i => vol (N i-d) / vol (N i)) U (𝓝 1) :=
    (small_collar d).comp grow
  have wl : Continuous weightLoss := by
    unfold weightLoss cost
    fun_prop
  have right := (((quota.mul (((continuous_block d v).tendsto h).comp near)).add
      ((tendsto_const_nhds (x := (1:ℝ)) |>.sub quota).mul ((wl.tendsto h).comp near))).add
      ((edge_excess.comp grow).mul_const (Real.log 2))).sub (pressure_move grow near)
  simp only [one_mul,sub_self,zero_mul,add_zero] at right
  filter_upwards [grow.eventually (eventually_ge_atTop d),
    right.eventually (ge_mem_nhds le)] with i hi b
  exact (le_sub_iff_add_le'.mpr (average_log (N i) d hi (f i) v)).trans b

theorem window_zero (grow : Tendsto N U atTop)
    (ha : Tendsto (fun i => slope (N i) (f i)) U (𝓝 a)) (d : ℕ) (l : Tilt) :
    Tendsto (fun i => ∑ j, l j*(windowSlope (N i) d (f i) j -
      vol (N i-d)/vol (N i)*a j)) U (𝓝 0) := by
  have quota : Tendsto (fun i => vol (N i-d) / vol (N i)) U (𝓝 1) :=
    (small_collar d).comp grow
  have lim := tendsto_finsetSum (univ : Finset (Fin 4)) fun j _ =>
    ((tendsto_pi_nhds.mp (window_move grow ha d) j).sub (quota.mul_const (a j))).const_mul (l j)
  simpa only [one_mul,sub_self,mul_zero,sum_const_zero] using lim

theorem Exposed.absolute {v : Tilt} (e : Exposed h a v) (grow : Tendsto N U atTop)
    (near : Tendsto f U (𝓝 h)) (ha : Tendsto (fun i => slope (N i) (f i)) U (𝓝 a))
    {ε : ℝ} (he : 0 < ε) (j : Fin 4) :
    ∀ᶠ d in atTop, ∀ᶠ i in U, deviation (N i) d (f i) a j ≤ ε := by
  obtain ⟨l,t,ht,p⟩ := e.probes (show 0 < ε/4 by positivity) j
  filter_upwards [p] with d hd
  have lim := demand_limit grow near d (probe d a l t j)
    (show blockCost d h (probe d a l t j) - bulkP h < t * (ε/2) by
      linarith only [hd,mul_pos ht he])
  filter_upwards [lim,(window_zero grow ha d l).eventually
    (le_mem_nhds (show -(ε/2) < 0 by linarith))] with i hi wi
  rw [demand_probe,mul_le_mul_iff_right₀ ht] at hi
  change -(ε/2) ≤ _ at wi
  linarith only [hi,wi]

theorem Exposed.concentrates {v : Tilt} (e : Exposed h a v) (grow : Tendsto N U atTop)
    (near : Tendsto f U (𝓝 h)) (ha : Tendsto (fun i => slope (N i) (f i)) U (𝓝 a)) :
    Concentrates U N f a := by
  intro ε he
  have hq : ∀ᶠ d in atTop, ∀ j : Fin 4, ∀ᶠ i in U, deviation (N i) d (f i) a j ≤ ε/8 :=
    eventually_all.mpr (e.absolute grow near ha (by positivity))
  filter_upwards [hq] with d hd
  have quota : Tendsto (fun i => vol (N i-d) / vol (N i)) U (𝓝 1) := (small_collar d).comp grow
  filter_upwards [eventually_all.mpr hd,quota.eventually
    (le_mem_nhds (show 1-ε/8 < 1 by linarith))] with i hi ui
  have s := sum_le_sum (s := univ) (fun j _ => hi j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  change 1-ε/8 ≤ vol (N i-d)/vol (N i) at ui
  apply (trial_upper _ _ _ _ e.1.1.1).trans
  norm_num at s
  linarith only [s,ui]
end

end DiamondDimerizationEntropy.PairGraph
