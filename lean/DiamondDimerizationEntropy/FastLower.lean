module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastLower.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastAligned

/-! Pass both bounds for the same finite optimizer to the half-cylinder. No nonlinear weak continuity of the response is used. -/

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

namespace LimitData
variable (a : LimitData i N H β Z V C)

  (u : Lip 2 1 U) (w : TendstoLocallyUniformly V U atTop)

include a
omit [NeZero i] in
theorem meshes (n : ℕ) : ∀ᶠ j in atTop, mesh i n ∣ N j :=
  a.div _ (a.odd.mul (show Odd (2*n+1) from ⟨n,rfl⟩))

include u w

theorem lower : FiniteCost F (cell 1) U ∧ energy F (cell 1) U ≤ C := by
  obtain ⟨j,hj,l,z,e,p⟩ := ScalarGrid.select w a.meshes
  apply exhaust material u
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have lim := avg_limit (l := l) material.x.le material.z.le F_continuous u
    (fun n => a.lip (j n)) (mesh_limit i)
    (.of_forall fun n => coord_multiple (mesh i n) h) (p h)
  apply ((a.bound h).comp hj).le lim
  filter_upwards [hj.eventually (a.fixed h)] with n g
  simpa only [zero_mul,add_zero] using aligned n control_zero hh g.1 g.2 (e n)

theorem estimate (r : Controls ε c) (pos : 0 < c) :
    energy (F) (cell 1) U +
      c*(energy (observedQ) (box (1/(i:ℝ))) U - 1/(i:ℝ)*ε) ≤ C := by
  obtain ⟨j,hj,l,z,e,p⟩ := ScalarGrid.select w a.meshes
  have obs := avg_limit (l := l) material.x.le material.z.le (observed_cont) u
    (fun n => a.lip (j n)) (mesh_limit i) (.of_forall fun n => mesh_coord i n) (p _)
  rw [← le_sub_iff_add_le]
  refine (exhaust material u ?_).2
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have lim := avg_limit (l := l) material.x.le material.z.le F_continuous u
    (fun n => a.lip (j n)) (mesh_limit i)
    (.of_forall fun n => coord_multiple (mesh i n) h) (p h)
  have q := ((a.bound h).add (upper_scale a.test pos)).comp hj
  rw [add_zero] at q
  rw [le_sub_iff_add_le]
  apply q.le (lim.add ((obs.sub_const _).const_mul _))
  filter_upwards [hj.eventually (a.fixed h)] with n g
  exact aligned n r hh g.1 g.2 (e n)

theorem nonpositive (e : C ≤ energy (F) (cell 1) U) :
    energy (observedQ) (box (1/(i:ℝ))) U ≤ 0 := by
  by_contra! h
  have p := res_pos i
  let ε := energy (observedQ) (box (1/(i:ℝ))) U*i/2
  have t : 0 < ε := by unfold ε; positivity
  obtain ⟨c,hc,l⟩ := separation t
  have b := (a.estimate u w l hc).trans e
  have q : 1/(i:ℝ)*ε = energy (observedQ) (box (1/(i:ℝ))) U/2 := by
    unfold ε
    field_simp
  rw [q] at b
  exact (lt_add_of_pos_right _ (mul_pos hc (sub_pos.mpr (half_lt_self h)))).not_ge b

end LimitData

end
end DiamondDimerizationEntropy.Fast
