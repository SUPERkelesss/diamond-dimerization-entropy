module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastMatch.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastTraceLimit

/-! Bounded penalized costs force exact equality of the limiting primitive traces, up to the additive height constant. -/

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

def Match (U W : P → ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, U (x,0)-U 0 = W (x,0)-W 0

theorem Match.all (e : Match U W) (u : Period 1 (1/4) U) (w : Period 1 (1/4) W) (x : ℝ) :
    U (x,0)-U 0 = W (x,0)-W 0 := by
  have f : Function.Periodic (fun y => U (y,0)-W (y,0)) 1 := by
    intro y
    simp only [u y 0,w y 0,add_sub_add_right_eq_sub]
  have l := (f.int_mul ⌊x⌋).sub_eq x
  rw [mul_one] at l
  have z := e (x-⌊x⌋) ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one x]⟩
  linarith only [z,l]

theorem base_cont (u : Lip 2 1 U) : Continuous (base U) := by
  have e := (u.loc (by norm_num) zero_le_one).continuous
  unfold base
  fun_prop

theorem match_of_integral (a : Lip 2 1 U) (b : Lip 2 1 W)
    (h : (∫ x in Set.Icc (0:ℝ) 1, (base U x-base W x)^2) ≤ 0) : Match U W := by
  have c := ((base_cont a).sub (base_cont b)).pow 2
  have g := c.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  have z := integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) g
  have e := z.mp (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
  have p := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one e c.continuousOn
    continuous_const.continuousOn
  intro x hx
  have z' := sub_eq_zero.mp (sq_eq_zero_iff.mp (p hx))
  unfold base at z'
  linarith only [z']

theorem stiff {f : ℕ → ℝ} (b : ∀ n, 0 ≤ D n) (l : Tendsto D atTop atTop)
    (e : Tendsto f atTop (𝓝 ε)) (h : Upper (fun n => D n/16*f n) C) : ε ≤ 0 := by
  by_contra! p
  obtain ⟨n,⟨hn,fn⟩,q⟩ := (((h 1 one_pos).and
    (e.eventually (lt_mem_nhds (half_lt_self p)))).and
    (l.eventually (eventually_gt_atTop ((C+1)*32/ε)))).exists
  have r := (div_lt_iff₀ p).mp q
  linarith only [hn,r,mul_le_mul_of_nonneg_left fn.le (b n)]

theorem forced_match
    (l : Tendsto N atTop atTop) (a : Lip 2 1 U) (b : Lip 2 1 W)
    (c : TriangleHeight.Secant W)
    (av : ∀ n, Lip 2 1 (V n))
    (v0 : ∀ p, Tendsto (fun n => V n p) atTop (𝓝 (U p)))
    (pres : ∀ n, Presents (N n) (H n) (V n) (actual (Z n)))
    (hu : ∀ n, half ((Z n).b 0))
    (d : ∀ n, 0 ≤ D n) (dl : Tendsto D atTop atTop)
    (cost : Upper (fun n => (force (N n) W (d n)).cost ((Z n).b 0)) C) : Match U W := by
  have hv (n) : half ((realize (N n) W).b 0) := realized_half c
  apply match_of_integral a b
  refine stiff d dl (distance_limit hu hv ?_ ?_) cost
  · exact fun _ => primitive_limit l av v0 (fun n _ hi => primitive_bottom (pres n) hi.le)
  exact fun _ => primitive_limit l (fun _ => b) (fun _ => tendsto_const_nhds) (fun n _ hi =>
    primitive_bottom (realizes (N n) W 0) hi.le)

end
end DiamondDimerizationEntropy.Fast
