module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastTracePenalty.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastPrimitive

/-! A penalty on the cumulative trace. Its gradient is uniformly bounded in variation even on arbitrarily fine grids. -/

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

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {U : P → ℝ} {b j y : ℝ}
  {u v : ZMod N → ℝ} {T : ℕ → ℝ} {i : ℕ} {w : ℝ}

def distanceSq (u v : ZMod N → ℝ) :=
  𝔼 i ∈ range N, (primitive u i-primitive v i)^2

def adjoint (u v : ZMod N → ℝ) (x : ZMod N) :=
  𝔼 i ∈ range N, (2*(primitive u i-primitive v i))*test N i x

theorem adjoint_dot (u v b : ZMod N → ℝ) :
    dot (adjoint u v) b =
    𝔼 i ∈ range N, (2*(primitive u i-primitive v i))*dot (test N i) b := by
  simp only [dot,adjoint,expect_mul,mul_expect,mul_assoc]
  rw [expect_comm]

def traceLoss (v : ZMod N → ℝ) : Penalty (ZMod N) where
  cost u := distanceSq u v
  grad u := adjoint u v
  cont := by
    simp only [distanceSq,primitive,dot,expect_eq_sum_div_card]
    fun_prop
  quad u b := by
    refine ⟨𝔼 i ∈ range N, (dot (test N i) (b-u))^2,expect_nonneg fun _ _ => sq_nonneg _,?_⟩
    intro r
    simp only [distanceSq,primitive_chord,adjoint_dot,mul_expect,← expect_add_distrib]
    exact expect_congr rfl fun _ _ => by ring

theorem dist_nonneg (u v : ZMod N → ℝ) : 0 ≤ distanceSq u v :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem trace_tame (h : half v) : Tame (traceLoss v) 16 := by
  have b {u : ZMod N → ℝ} (a : half u) (i : ℕ) : |primitive u i-primitive v i| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (primitive_bound a i) (primitive_bound h i)).trans_eq
      (by norm_num))
  refine ⟨by norm_num,fun u hu => ⟨dist_nonneg u v,?_⟩,fun u hu => ?_⟩
  · exact expect_le (nonempty_range_iff.mpr (NeZero.ne N)) fun i _ =>
      (sq_le_sq' (abs_le.mp (b hu i)).1 (abs_le.mp (b hu i)).2).trans (by norm_num)
  apply budget_avg (nonempty_range_iff.mpr (NeZero.ne N))
  intro i _
  apply ((test_budget N i).scale (2*(primitive u i-primitive v i))).mono
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [b hu i]

def force (N : ℕ) [NeZero N] (U : P → ℝ) {D : ℝ} (hd : 0 ≤ D) :=
  (traceLoss ((realize N U).b 0)).times (show 0 ≤ D/16 by positivity)

theorem force_tame (u : TriangleHeight.Secant U) (N : ℕ) [NeZero N] (hd : 0 ≤ D) :
    Tame (force N U hd) D := by
  have a := trace_tame (v := (realize N U).b 0) (realized_half u)
  refine ⟨hd,?_,?_⟩
  · intro v hv
    have e := a.cost v hv
    refine ⟨mul_nonneg (by positivity) e.1,?_⟩
    exact (mul_le_mul_of_nonneg_left e.2 (show 0 ≤ D/16 by positivity)).trans_eq (by ring)
  intro v hv
  apply ((a.grad v hv).scale (D/16)).mono
  rw [abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

theorem force_zero (U : P → ℝ) (N : ℕ) [NeZero N] (hd : 0 ≤ D) :
    (force N U hd).cost ((realize N U).b 0) = 0 := by
  simp [force,Penalty.times,traceLoss,distanceSq]

end
end DiamondDimerizationEntropy.Fast
