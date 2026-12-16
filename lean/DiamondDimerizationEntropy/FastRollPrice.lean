module

public import DiamondDimerizationEntropy.FastAccuracy
public import DiamondDimerizationEntropy.FastDiagonals

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))} {Q : ∀ n, Penalty (ZMod (N n))}
  {U W : P → ℝ} {i : ℕ} [NeZero i] {C c ε : ℝ}

variable {K : ℕ} [NeZero K] {r : ℝ} {f : ℝ → ℝ}

theorem roll_price (u : Lip 2 1 U) (n : Tendsto N atTop atTop)
    (lb : Tendsto β atTop (𝓝 0)) (hb : ∀ l, |β l| ≤ 1) (k : ℕ) :
    Tendsto (fun l => price (N l) (k*N l) F (roll K (N l) (β l) U)) atTop
      (𝓝 (energy F (box k) U)) := by
  apply field_limit F_continuous (.of_forall fun l => coord_multiple (N l) k)
    (fun l => roll_rect u (hb l))
  filter_upwards [ae_restrict_mem (box_meas k),ae_restrict_of_ae
    (LogMin.ae_diff (u.loc material.x.le material.z.le))] with p hp d
  have lim : Tendsto (fun l => block (N l) (stencil (N l) (roll K (N l) 0 U)) p)
      atTop (𝓝 (PlaneGradient.slope U p)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [n.eventually (accurate (K := K) d (half_pos he))] with l hl
    exact (hl.sample_bound d hp).trans_lt (half_lt_self he)
  have e := lim.add (lb.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  rw [show ((0,0):P) = 0 from rfl,add_zero] at e
  apply e.congr
  intro l
  ext <;> simp only [block,stencil,Prod.fst_add,Prod.snd_add,roll_dx,roll_dz,add_zero]

theorem trial_price (a : Candidate f U) (n : Tendsto N atTop atTop)
    (lb : Tendsto β atTop (𝓝 0)) (hb : ∀ l, |β l| ≤ 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Upper (fun l => price (N l) (k*N l) F (roll K (N l) (β l) (mix r U)))
      (energy F (cell 1) U) := by
  have h := mix_lip a.lip hr
  obtain ⟨m,le⟩ := mix_cost a hr
  intro ε he
  have w := (box_le material h m k).trans le
  exact (roll_price (K := K) h n lb hb k).eventually
    (ge_mem_nhds (w.trans_lt (lt_add_of_pos_right _ he)))

end
end DiamondDimerizationEntropy.Fast
