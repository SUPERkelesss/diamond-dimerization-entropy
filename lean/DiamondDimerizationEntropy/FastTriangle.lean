module

public import DiamondDimerizationEntropy.FastLower
public import DiamondDimerizationEntropy.LogLocal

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

theorem avg_mem {N K t l : ℕ} [NeZero N] [NeZero l] [NeZero K]
    {V : Flow (ZMod N)} {b : ℝ} {p : P}
    (v : Scalar up (t*l) b V) (a : Presents N (t*l) U (actual V))
    (e : N = K*l) (hp : p ∈ box (ScalarGrid.coord K t)) :
    block K (avg K l U) p ∈ triangle := by
  obtain ⟨r,s⟩ := ix_mem hp
  have w := (bundle_cost (A := field V) (i := ix K p.1) (k := ix K p.2) (l := l)
    (fun _ _ _ hy => v.free.ok _ (shifted_lt s hy) _)).1
  rw [block,← slope_bundle a e r s]
  exact (projected w).1

theorem LimitData.triangle_ae (a : LimitData i N H β Z V C)
    (u : Lip 2 1 U) (w : TendstoLocallyUniformly V U atTop) :
    ∀ᵐ p ∂μ.restrict (cell 1), PlaneGradient.slope U p ∈ triangle := by
  obtain ⟨j,hj,l,z,e,d⟩ := ScalarGrid.select w a.meshes
  filter_upwards [ae_restrict_mem (μ := μ) (PlaneClass.cell_measurable 1),
    ae_restrict_of_ae (LogMin.ae_diff (u.loc material.x.le material.z.le))] with p hp hd
  obtain ⟨h,hh⟩ := exists_nat_gt p.2
  have hx : p ∈ box (h:ℝ) := ⟨hp.1,le_of_lt hp.2,hh⟩
  have r := point_limit (l := l) (mesh_limit i)
    (.of_forall fun n => ⟨_,coord_multiple (mesh i n) h⟩) (d h) hx hd
  apply LogLocal.compact_triangle.isClosed.mem_of_tendsto r
  filter_upwards [hj.eventually (a.fixed h)] with n g
  have eq : h*N (j n) = h*mesh i n*l n := by rw [e,mul_assoc]
  rw [eq] at g
  exact avg_mem g.1 g.2 (e n) (by rwa [coord_multiple])


end
end DiamondDimerizationEntropy.Fast
