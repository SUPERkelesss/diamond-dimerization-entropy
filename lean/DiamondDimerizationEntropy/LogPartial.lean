module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogPartial.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Weak partial derivatives in log coordinates. For integration by parts
extend U from the compact support of the test function. Only points at
which the test function is nonzero need agreement in a neighborhood. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogPartial
open MeasureTheory LogGeometry SlabIntegral Filter Real Topology
noncomputable section

variable {U φ : P → ℝ} {d : LogGeometry.Field}

theorem direction (hu : LocallyLipschitz U) (hc : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (v : P) :
    Integrable (fun x => φ x * lineDeriv ℝ U x v) μ ∧
    Integrable (fun x => lineDeriv ℝ φ x v * U x) μ ∧
    (∫ x, φ x * lineDeriv ℝ U x v ∂μ) = -(∫ x, lineDeriv ℝ φ x v * U x ∂μ) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact (tsupport φ) from hs) hu.locallyLipschitzOn
  obtain ⟨V,hV,he⟩ := hK.extend_real
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc (by simp)
  have diff (x : P) : DifferentiableAt ℝ φ x := (hc.differentiable (by simp)).differentiableAt
  have eq (x : P) : φ x * lineDeriv ℝ U x v = φ x * lineDeriv ℝ V x v := by
    by_cases hx : φ x = 0
    · simp [hx]
    have h : U =ᶠ[𝓝 x] V := by
      filter_upwards [hc.continuous.continuousAt.eventually_ne hx] with y hy
      exact he (subset_tsupport φ hy)
    exact congrArg (φ x * ·) h.lineDeriv_eq
  have right (x : P) : lineDeriv ℝ φ x (-v) * V x = -(lineDeriv ℝ φ x v * U x) := by
    rw [(diff x).lineDeriv_eq_fderiv,(diff x).lineDeriv_eq_fderiv,map_neg,neg_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [he hx]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  simp_rw [eq]
  refine ⟨(hV.locallyIntegrable_lineDeriv v).integrable_smul_left_of_hasCompactSupport
    hc.continuous hs,?_,?_⟩
  · simp_rw [(diff _).lineDeriv_eq_fderiv]
    let ev : StrongDual ℝ P → ℝ := fun L => L v
    change Integrable (fun x => (ev ∘ fderiv ℝ φ) x * U x) μ
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).mul hu.continuous
    · exact ((hs.fderiv ℝ).comp_left rfl).mul_right
  · have parts := hV.integral_lineDeriv_mul_eq (μ := μ) hD hs v
    simp_rw [right,integral_neg] at parts
    simpa only [mul_comm (φ _)] using parts

theorem first_eq (f : P → ℝ) (x : P) :
    lineDeriv ℝ f x (1,0) = deriv (fun s => f (s,x.2)) x.1 := by
  unfold lineDeriv
  have eq (t : ℝ) : x + t • ((1,0) : P) = (x.1+t,x.2) := by ext <;> simp
  simp_rw [eq]
  simpa only [add_zero] using deriv_comp_const_add (fun s => f (s,x.2)) x.1 0

theorem second_eq (f : P → ℝ) (x : P) :
    lineDeriv ℝ f x (0,1) = deriv (fun l => f (x.1,l)) x.2 := by
  unfold lineDeriv
  have eq (t : ℝ) : x + t • ((0,1) : P) = (x.1,x.2+t) := by ext <;> simp
  simp_rw [eq]
  simpa only [add_zero] using deriv_comp_const_add (fun l => f (x.1,l)) x.2 0

theorem first (hu : LocallyLipschitz U) (hg : IsGradient U d)
    (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => φ x * (exp x.2 * (d x).1)) μ ∧
    Integrable (fun x => deriv (fun s => φ (s,x.2)) x.1 * U x) μ ∧
    (∫ x, φ x * (exp x.2 * (d x).1) ∂μ) =
      -(∫ x, deriv (fun s => φ (s,x.2)) x.1 * U x ∂μ) := by
  obtain ⟨hi,hj,h⟩ := direction hu hc hs (1,0)
  simp_rw [first_eq φ] at hj h
  have eq : (fun x => φ x * lineDeriv ℝ U x (1,0)) =ᵐ[μ]
      (fun x => φ x * (exp x.2 * (d x).1)) := by
    filter_upwards [hg] with x hx
    rw [first_eq,hx.1.deriv]
  exact ⟨hi.congr eq,hj,(integral_congr_ae eq.symm).trans h⟩

theorem second (hu : LocallyLipschitz U) (hg : IsGradient U d)
    (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => φ x * (exp x.2 * (x.1*(d x).1-(d x).2))) μ ∧
    Integrable (fun x => deriv (fun l => φ (x.1,l)) x.2 * U x) μ ∧
    (∫ x, φ x * (exp x.2 * (x.1*(d x).1-(d x).2)) ∂μ) =
      -(∫ x, deriv (fun l => φ (x.1,l)) x.2 * U x ∂μ) := by
  obtain ⟨hi,hj,h⟩ := direction hu hc hs (0,1)
  simp_rw [second_eq φ] at hj h
  have eq : (fun x => φ x * lineDeriv ℝ U x (0,1)) =ᵐ[μ]
      (fun x => φ x * (exp x.2 * (x.1*(d x).1-(d x).2))) := by
    filter_upwards [hg] with x hx
    rw [second_eq,hx.2.deriv]
  exact ⟨hi.congr eq,hj,(integral_congr_ae eq.symm).trans h⟩

end
end DiamondDimerizationEntropy.LogPartial
