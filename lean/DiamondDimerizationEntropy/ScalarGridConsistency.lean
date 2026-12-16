module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridConsistency.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridEdges

/-! Averages of fine gradients converge to the true slope on every mesoscopic sequence with vanishing relative height error. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {K l t i k : ℕ} [NeZero K] [NeZero l] {a b s ε : ℝ} {U V : P → ℝ} {p : P}

theorem Tangent.cell (d : DifferentiableAt ℝ U p)
    (h : Tangent K (coord K t) ε V U p) (hp : p ∈ box (coord K t))
    (l : ℕ) [NeZero l] :
    dist (block K (pair l (stencil (K*l) V)) p) (PlaneGradient.slope U p) ≤ ε := by
  let i := ix K p.1
  let k := ix K p.2
  have x := coord_mono K (Nat.le_succ i)
  have z := coord_mono K (Nat.le_succ k)
  have m : (K:ℝ)*(1/(K:ℝ)) = 1 := by field_simp [(res_pos K).ne']
  have w := nonempty_range_iff.mpr (NeZero.ne l)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · change |(𝔼 u ∈ range l, 𝔼 v ∈ range l, dx (K*l) V (i*l+u) (k*l+v+1))-_| ≤ ε
    rw [expect_comm]
    apply abs_mean_const w
    intro v hv
    have q := point_near hp (Set.right_mem_Icc.mpr x) (small_coord K l (mem_range.mp hv))
    have r := point_near hp (Set.left_mem_Icc.mpr x) (small_coord K l (mem_range.mp hv))
    have e := h.edge q.1 r.1 q.2 r.2
    rw [Prod.mk_sub_mk,sub_self,coord_step,Prod.smul_mk,smul_eq_mul,smul_zero,
      m,(slope_axes d).1] at e
    rw [edge_x]
    exact e
  · change |(𝔼 u ∈ range l, 𝔼 v ∈ range l, dz (K*l) V (i*l+u+1) (k*l+v))-_| ≤ ε
    apply abs_mean_const w
    intro u hu
    have q := point_near hp (small_coord K l (mem_range.mp hu)) (Set.right_mem_Icc.mpr z)
    have r := point_near hp (small_coord K l (mem_range.mp hu)) (Set.left_mem_Icc.mpr z)
    have e := h.edge q.1 r.1 q.2 r.2
    rw [Prod.mk_sub_mk,sub_self,coord_step,Prod.smul_mk,smul_zero,smul_eq_mul,m] at e
    rw [edge_z,← (slope_axes d).2,← neg_sub (V (coord (K*l) (i*l+u+1),coord K (k+1))) (V (coord (K*l) (i*l+u+1),coord K k)),mul_neg,neg_sub_neg,
      abs_sub_comm]
    exact e

def avg (K l : ℕ) (V : P → ℝ) := pair l (stencil (K*l) V)

theorem point_limit {K l : ℕ → ℕ} [∀ n, NeZero (K n)] [∀ n, NeZero (l n)]
    {V : ℕ → P → ℝ} (hK : Tendsto K atTop atTop)
    (cut : ∀ᶠ n in atTop, ∃ t, coord (K n) t = s)
    (err : ∀ᶠ n in atTop, Close (K n) s (V n) U)
    (hp : p ∈ box s) (d : DifferentiableAt ℝ U p) :
    Tendsto (fun n => block (K n) (avg (K n) (l n) (V n)) p)
      atTop (𝓝 (PlaneGradient.slope U p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [cut,err,hK.eventually (tangent s d (half_pos e))] with n c u h
  obtain ⟨t,rfl⟩ := c
  exact ((h _ u).cell d hp _).trans_lt (half_lt_self e)

end
end DiamondDimerizationEntropy.ScalarGrid
