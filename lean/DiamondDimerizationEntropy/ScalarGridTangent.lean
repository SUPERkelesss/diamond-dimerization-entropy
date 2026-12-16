module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridTangent.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridBox

/-! Uniform control of all edge quotients inside the cell of a differentiability point, including perturbations smaller than the cell width. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {N : ℕ} [NeZero N] {U V : P → ℝ} {p : P} {s ε : ℝ}

def Close (N : ℕ) (s : ℝ) (V U : P → ℝ) :=
  ∀ q ∈ closed s, |V q-U q| ≤ 1/(N:ℝ)^2

def Tangent (N : ℕ) (s ε : ℝ) (V U : P → ℝ) (p : P) :=
  ∀ q ∈ closed s, dist q p ≤ 1/(N:ℝ) →
    |V q-U p-fderiv ℝ U p (q-p)| ≤ (ε/2)/N

theorem tangent (s : ℝ) (h : DifferentiableAt ℝ U p) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ V, Close N s V U → Tangent N s ε V U p := by
  have e := h.hasFDerivAt.isLittleO.bound (show 0 < ε/4 by positivity)
  obtain ⟨r,hr,z⟩ := Metric.mem_nhds_iff.mp e
  have lim : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually (gt_mem_nhds hr),
    lim.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with N hn d l
  intro V v q hq near
  have c : q ∈ Metric.ball p r := near.trans_lt d
  have t : |U q-U p-fderiv ℝ U p (q-p)| ≤ (ε/4)*(1/(N:ℝ)) := by
    have b := z c
    change ‖U q-U p-fderiv ℝ U p (q-p)‖ ≤ (ε/4)*‖q-p‖ at b
    rw [Real.norm_eq_abs,← dist_eq_norm] at b
    exact b.trans (mul_le_mul_of_nonneg_left near (by positivity))
  have b := v q hq
  have m : 1/(N:ℝ)^2 ≤ ε/4*(1/(N:ℝ)) := by
    rw [show 1/(N:ℝ)^2 = (1/(N:ℝ))^2 by ring]
    exact (sq _).trans_le (mul_le_mul_of_nonneg_right (le_of_lt l) (by positivity))
  rw [show V q-U p-fderiv ℝ U p (q-p) = (V q-U q)+(U q-U p-fderiv ℝ U p (q-p)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (b.trans m) t).trans_eq ?_)
  ring

theorem Tangent.edge (t : Tangent N s ε V U p) {q r : P}
    (hq : q ∈ closed s) (hr : r ∈ closed s)
    (dq : dist q p ≤ 1/(N:ℝ)) (dr : dist r p ≤ 1/(N:ℝ)) :
    |N*(V q-V r)-fderiv ℝ U p ((N:ℝ) • (q-r))| ≤ ε := by
  have b := t q hq dq
  have c := t r hr dr
  rw [map_smul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (res_pos N),mul_comm]
  rw [← le_div_iff₀ (res_pos N)]
  rw [map_sub] at b c ⊢
  rw [show ε/2/(N:ℝ) = ε/(N:ℝ)/2 by ring] at b c
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp c]

theorem slope_axes (h : DifferentiableAt ℝ U p) :
    fderiv ℝ U p (1,0) = (PlaneGradient.slope U p).1 ∧
    -fderiv ℝ U p (0,1) = (PlaneGradient.slope U p).2 := by
  rw [← h.lineDeriv_eq_fderiv,← h.lineDeriv_eq_fderiv,LogPartial.first_eq,LogPartial.second_eq]
  exact ⟨rfl,rfl⟩

end
end DiamondDimerizationEntropy.ScalarGrid
