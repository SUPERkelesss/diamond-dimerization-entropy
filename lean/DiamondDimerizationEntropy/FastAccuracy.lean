module

public import DiamondDimerizationEntropy.FastRoll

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

open TriangleHeight
variable {N K i k : ℕ} [NeZero N] [NeZero K] {B r : ℝ} {U : P → ℝ} {f : ℝ → ℝ}

variable {p : P} {s ε : ℝ}

/-- With finitely many translated samples the nodes stay within K/N of p. -/
theorem shifted_near {x : ℝ} (h : 0 ≤ x) (a : i ≤ K) :
    dist (ScalarGrid.coord N (ix N x+i)) x ≤ (K:ℝ)/N := by
  have e : ScalarGrid.coord N (ix N x+i) = ScalarGrid.coord N (ix N x) + (i:ℝ)/N := by
    rw [ScalarGrid.coord,ScalarGrid.coord,Nat.cast_add,add_div]
  have z := ix_cell N h
  rw [Real.dist_eq,abs_le,e]
  have b : (i:ℝ)/N ≤ (K:ℝ)/N := coord_mono N a
  have c : 1/(N:ℝ) ≤ (K:ℝ)/N :=
    div_le_div_of_nonneg_right (by exact_mod_cast NeZero.pos K) (res_pos N).le
  constructor <;> linarith only [z.1,z.2,coord_step (ix N x) N,b,c,
    show 0 ≤ (i:ℝ)/N by positivity]

def Accurate (K N : ℕ) (ε : ℝ) (U : P → ℝ) (p : P) :=
  ∀ q : P, dist q p ≤ (K:ℝ)/N →
    |U q-U p-fderiv ℝ U p (q-p)| ≤ (ε/2)/N

theorem accurate (h : DifferentiableAt ℝ U p) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Accurate K N ε U p := by
  have k := res_pos K
  have e := h.hasFDerivAt.isLittleO.bound (show 0 < ε/2/(K:ℝ) by positivity)
  obtain ⟨r,hr,z⟩ := Metric.mem_nhds_iff.mp e
  have lim : Tendsto (fun N : ℕ => (K:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually (gt_mem_nhds hr)] with N hn d
  intro q near
  have c : q ∈ Metric.ball p r := near.trans_lt d
  have b := z c
  change ‖U q-U p-fderiv ℝ U p (q-p)‖ ≤ (ε/2/(K:ℝ))*‖q-p‖ at b
  rw [Real.norm_eq_abs,← dist_eq_norm] at b
  refine (b.trans (mul_le_mul_of_nonneg_left near (by positivity))).trans_eq ?_
  field_simp

omit [NeZero K] in
theorem Accurate.edge (t : Accurate K N ε U p) {q r : P}
    (dq : dist q p ≤ (K:ℝ)/N) (dr : dist r p ≤ (K:ℝ)/N) :
    |N*(U q-U r)-fderiv ℝ U p ((N:ℝ) • (q-r))| ≤ ε := by
  have b := t q dq
  have c := t r dr
  rw [map_smul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (res_pos N),mul_comm]
  rw [← le_div_iff₀ (res_pos N)]
  rw [map_sub] at b c ⊢
  rw [show ε/2/(N:ℝ) = ε/(N:ℝ)/2 by ring] at b c
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp c]

theorem Accurate.sample_bound (h : Accurate K N ε U p) (d : DifferentiableAt ℝ U p)
    (hp : p ∈ box s) :
    dist (block N (stencil N (roll K N 0 U)) p) (PlaneGradient.slope U p) ≤ ε := by
  let i := ix N p.1
  let k := ix N p.2
  have m : (N:ℝ)*(1/(N:ℝ)) = 1 := by field_simp [(res_pos N).ne']
  have w := nonempty_range_iff.mpr (NeZero.ne K)
  have z : dist (ScalarGrid.coord N k) p.2 ≤ (K:ℝ)/N :=
    by simpa only [Nat.add_zero] using shifted_near (N := N) hp.2.1 (Nat.zero_le K)
  have u : dist (ScalarGrid.coord N (k+1)) p.2 ≤ (K:ℝ)/N :=
    shifted_near hp.2.1 (NeZero.pos K)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · change |dx N (roll K N 0 U) i (k+1) - _| ≤ ε
    rw [roll_dx,add_zero]
    apply abs_mean_const w
    intro j hj
    have a := (mem_range.mp hj)
    have b : dist (ScalarGrid.coord N (i+j+1)) p.1 ≤ (K:ℝ)/N := by
      rw [Nat.add_assoc]; exact shifted_near hp.1.1 a
    have c : dist (ScalarGrid.coord N (i+j)) p.1 ≤ (K:ℝ)/N := shifted_near hp.1.1 a.le
    have r := h.edge (q := (ScalarGrid.coord N (i+j+1),ScalarGrid.coord N (k+1)))
      (r := (ScalarGrid.coord N (i+j),ScalarGrid.coord N (k+1))) (max_le b u) (max_le c u)
    rw [Prod.mk_sub_mk,sub_self,coord_step,Prod.smul_mk,smul_eq_mul,smul_zero,m,
      (slope_axes d).1] at r
    exact r
  change |dz N (roll K N 0 U) (i+1) k - _| ≤ ε
  rw [roll_dz]
  apply abs_mean_const w
  intro j hj
  have a := mem_range.mp hj
  have b : dist (ScalarGrid.coord N (i+1+j)) p.1 ≤ (K:ℝ)/N := by
    rw [show i+1+j = i+(j+1) by omega]; exact shifted_near hp.1.1 a
  have r := h.edge (q := (ScalarGrid.coord N (i+1+j),ScalarGrid.coord N (k+1)))
    (r := (ScalarGrid.coord N (i+1+j),ScalarGrid.coord N k)) (max_le b u) (max_le b z)
  rw [Prod.mk_sub_mk,sub_self,coord_step,Prod.smul_mk,smul_zero,smul_eq_mul,m] at r
  rw [dz,← (slope_axes d).2,← neg_sub (node N U (i+1+j) (k+1)) (node N U (i+1+j) k),
    mul_neg,neg_sub_neg,abs_sub_comm]
  exact r

end
end DiamondDimerizationEntropy.Fast
