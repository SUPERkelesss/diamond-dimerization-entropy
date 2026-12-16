module

/- Adapted from ice-residual-entropy/lean/IceEntropy/WeakTests.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic.Linarith

/-! Uniform essential bounds extend convergence against compactly supported
smooth tests to all integrable tests on the logarithmic plane. -/

@[expose] public section
namespace DiamondDimerizationEntropy.WeakTests
open MeasureTheory Filter Topology LogGeometry SlabIntegral
noncomputable section

theorem approx {φ : P → ℝ} (hφ : Integrable φ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : P → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ Integrable ψ μ ∧
      (∫ x, ‖(φ-ψ) x‖ ∂μ) ≤ ε := by
  have hm := memLp_one_iff_integrable.mpr hφ
  obtain ⟨ψ,hs,hd,he⟩ := hm.exist_eLpNorm_sub_le (by simp) le_rfl hε
  have hi : Integrable ψ μ := hd.continuous.integrable_of_hasCompactSupport hs
  refine ⟨ψ,hd.of_le (by simp),hs,hi,?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hφ.sub hi).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm
    (hφ.sub hi), ENNReal.ofReal_le_ofReal_iff hε.le] at he
  exact he

theorem error {φ ψ h : P → ℝ} {C : ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (mh : Measurable h) (hh : ∀ᵐ x ∂μ, |h x| ≤ C) :
    dist (∫ x, φ x * h x ∂μ) (∫ x, ψ x * h x ∂μ) ≤
      (∫ x, ‖(φ-ψ) x‖ ∂μ) * C := by
  have hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hh
  have hs := mh.aestronglyMeasurable (μ := μ)
  rw [dist_eq_norm_sub, ← integral_sub (hφ.mul_bdd hs hb) (hψ.mul_bdd hs hb),
    ← integral_mul_const]
  simp_rw [← sub_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((hφ.sub hψ).mul_bdd hs hb).norm ((hφ.sub hψ).norm.mul_const C) ?_)
  filter_upwards [hb] with x hx
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem extend {f : ℕ → P → ℝ} {g : P → ℝ} {C : ℝ}
    (mf : ∀ n, Measurable (f n)) (mg : Measurable g)
    (hf : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) (hg : ∀ᵐ x ∂μ, |g x| ≤ C)
    (ht : ∀ φ : P → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x * f n x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)))
    (φ : P → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun n => ∫ x, φ x * f n x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨ψ,hd,hs,hi,ha⟩ := approx hφ (div_pos (by linarith : 0 < ε/3) hC)
  have hb : (∫ x, ‖(φ-ψ) x‖ ∂μ) * C ≤ ε/3 := by
    apply le_trans _ ((le_div_iff₀ hC).mp ha)
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C])
      (integral_nonneg fun _ => norm_nonneg _)
  filter_upwards [Metric.tendsto_nhds.mp (ht ψ hd hs) (ε/3) (by linarith)] with n hn
  have h1 := (error hφ hi (mf n) (hf n)).trans hb
  have h2 := (error hφ hi mg hg).trans hb
  rw [dist_comm] at h2
  exact (dist_triangle4 _ _ _ _).trans_lt
    (show dist (∫ x, φ x * f n x ∂μ) (∫ x, ψ x * f n x ∂μ) +
      dist (∫ x, ψ x * f n x ∂μ) (∫ x, ψ x * g x ∂μ) +
      dist (∫ x, ψ x * g x ∂μ) (∫ x, φ x * g x ∂μ) < ε by linarith)

end
end DiamondDimerizationEntropy.WeakTests
