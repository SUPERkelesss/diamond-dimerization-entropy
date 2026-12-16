module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastTraceLimit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastTracePenalty

/-! Convergence of the squared primitive discrepancy. Only pointwise height convergence and uniform Lipschitz bounds are needed. -/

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
  {T : ℕ → P → ℝ} {D : ℕ → ℝ} {u v : ∀ n, ZMod (N n) → ℝ}


theorem coord_limit (l : Tendsto N atTop atTop) {x : ℝ} (p : 0 ≤ x) :
    Tendsto (fun n => ScalarGrid.coord (N n) (ix (N n) x)) atTop (𝓝 x) := by
  have t : Tendsto (fun n => 1/(N n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop.comp l).inv_tendsto_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn
  exact (coord_near p (Set.left_mem_Icc.mpr (coord_mono (N n) (Nat.le_succ _)))).trans_lt hn

theorem primitive_limit (l : Tendsto N atTop atTop) (a : ∀ n, Lip 2 1 (V n))
    (w : ∀ p, Tendsto (fun n => V n p) atTop (𝓝 (U p)))
    (e : ∀ n i, i < N n → primitive (u n) i = base (V n) (ScalarGrid.coord (N n) i))
    {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n => primitive (u n) (ix (N n) x)) atTop (𝓝 (base U x)) := by
  have b : Tendsto (fun n => V n (ScalarGrid.coord (N n) (ix (N n) x),0))
      atTop (𝓝 (U (x,0))) := by
    have t := (((coord_limit l hx.1).sub_const x).abs.const_mul (2:ℝ))
    rw [sub_self,abs_zero,mul_zero] at t
    have s := squeeze_zero (fun n => abs_nonneg _) (fun n => (a n).x
      (ScalarGrid.coord (N n) (ix (N n) x)) x 0) t
    have f : Tendsto (fun n => V n (ScalarGrid.coord (N n) (ix (N n) x),0)-V n (x,0)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using s
    have y := f.add (w (x,0))
    simpa only [sub_add_cancel,zero_add] using y
  apply ((b.sub (w 0)).sub ((coord_limit l hx.1).div_const 4)).congr'
  exact .of_forall fun n => (e n _ (ix_lt (by rw [coord_one]; exact hx))).symm

theorem distance_limit
    (a : ∀ n, half (u n)) (b : ∀ n, half (v n))
    (h : ∀ x ∈ Set.Ico (0:ℝ) 1, Tendsto (fun n => primitive (u n) (ix (N n) x))
      atTop (𝓝 (base U x)))
    (g : ∀ x ∈ Set.Ico (0:ℝ) 1, Tendsto (fun n => primitive (v n) (ix (N n) x))
      atTop (𝓝 (base W x))) :
    Tendsto (fun n => distanceSq (u n) (v n)) atTop
      (𝓝 (∫ x in Set.Icc (0:ℝ) 1, (base U x-base W x)^2)) := by
  let f (n i : ℕ) := (primitive (u n) i-primitive (v n) i)^2
  have bd (n i) : |primitive (u n) i-primitive (v n) i| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (primitive_bound (a n) i) (primitive_bound (b n) i)).trans_eq
      (by norm_num))
  rw [integral_Icc_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  simp only [distanceSq,← ix_mean]
  apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ))
  · exact fun n => ((measurable_of_countable (f n)).comp (ix_meas (N n))).aestronglyMeasurable
  · exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  · intro n
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have w := abs_le.mp (bd n (ix (N n) x))
    exact (sq_le_sq' w.1 w.2).trans_eq (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact ((h x hx).sub (g x hx)).pow 2

end
end DiamondDimerizationEntropy.Fast
