module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogWeak.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogPartial
public import DiamondDimerizationEntropy.WeakTests
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Ring

/-! Weak convergence of log-coordinate gradients. Compact tests allow
the exponential weights to be removed before extending to all L¹ tests. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogWeak
open LogGeometry SlabIntegral AngularDomination Filter Topology MeasureTheory Real
noncomputable section

variable {U : ℕ → P → ℝ} {V φ : P → ℝ} {d : ℕ → LogGeometry.Field}
    {e : LogGeometry.Field}

theorem compact_test (hu : ∀ n, Continuous (U n)) (hv : Continuous V)
    (lim : TendstoLocallyUniformly U V atTop) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ x * U n x ∂μ) atTop (𝓝 (∫ x, φ x * V x ∂μ)) := by
  have un := tendstoLocallyUniformly_iff_forall_isCompact.mp lim (tsupport φ) hs
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖φ x‖ * (‖V x‖+1))
  · exact Eventually.of_forall fun n => (hc.mul (hu n)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp un 1 one_pos] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have he := hn x hx
      rw [dist_comm,dist_eq_norm_sub] at he
      linarith [norm_sub_norm_le (U n x) (V x)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · apply (hc.norm.mul (hv.norm.add continuous_const)).integrable_of_hasCompactSupport
    have h : HasCompactSupport (fun x => ‖φ x‖) := hs.comp_left norm_zero
    exact h.mul_right
  · exact Eventually.of_forall fun x => (lim.tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)).const_mul _

private theorem partial_test (hu : ∀ n, Continuous (U n)) (hv : Continuous V)
    (lim : TendstoLocallyUniformly U V atTop) (hc : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (v : P) :
    Tendsto (fun n => ∫ x, lineDeriv ℝ φ x v * U n x ∂μ) atTop
      (𝓝 (∫ x, lineDeriv ℝ φ x v * V x ∂μ)) := by
  simp_rw [(hc.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  apply compact_test hu hv lim
  · exact (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  · let ev : StrongDual ℝ P → ℝ := fun L => L v
    change HasCompactSupport (ev ∘ fderiv ℝ φ)
    exact (hs.fderiv ℝ).comp_left rfl

theorem smooth (hu : ∀ n, LocallyLipschitz (U n)) (hv : LocallyLipschitz V)
    (lim : TendstoLocallyUniformly U V atTop) (hd : ∀ n, IsGradient (U n) (d n))
    (he : IsGradient V e) (l : P →L[ℝ] ℝ)
    (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ x * l (d n x) ∂μ) atTop (𝓝 (∫ x, φ x * l (e x) ∂μ)) := by
  let α := l (1,0)
  let β := l (0,1)
  have lin (x : P) : l x = x.1 * α + x.2 * β := by
    have h : x = x.1 • ((1,0) : P) + x.2 • ((0,1) : P) := by ext <;> simp
    exact (congrArg l h).trans (by rw [map_add,map_smul,map_smul]; rfl)
  let A := fun x : P => φ x * ((α+β*x.1) * exp (-x.2))
  let B := fun x : P => φ x * (-β * exp (-x.2))
  have ca : ContDiff ℝ 1 A := by unfold A; fun_prop
  have cb : ContDiff ℝ 1 B := by unfold B; fun_prop
  have sa : HasCompactSupport A := hs.mul_right
  have sb : HasCompactSupport B := hs.mul_right
  have parts (W : P → ℝ) (f : LogGeometry.Field) (hw : LocallyLipschitz W)
      (hf : IsGradient W f) :
      (∫ x, φ x * l (f x) ∂μ) =
        -(∫ x, lineDeriv ℝ A x (1,0) * W x ∂μ) +
        -(∫ x, lineDeriv ℝ B x (0,1) * W x ∂μ) := by
    obtain ⟨i,_,hi⟩ := LogPartial.first hw hf ca sa
    obtain ⟨j,_,hj⟩ := LogPartial.second hw hf cb sb
    simp_rw [LogPartial.first_eq A,LogPartial.second_eq B,← hi,← hj,← integral_add i j]
    apply integral_congr_ae
    filter_upwards with x
    rw [lin]
    unfold A B
    rw [exp_neg]
    have hn := (exp_pos x.2).ne'
    field_simp
    ring
  have cu := fun n => (hu n).continuous
  simp_rw [fun n => parts (U n) (d n) (hu n) (hd n),parts V e hv he]
  exact (partial_test cu hv.continuous lim ca sa (1,0)).neg.add
    (partial_test cu hv.continuous lim cb sb (0,1)).neg

theorem weak (hu : ∀ n, LocallyLipschitz (U n)) (hv : LocallyLipschitz V)
    (lim : TendstoLocallyUniformly U V atTop) (hd : ∀ n, IsGradient (U n) (d n))
    (he : IsGradient V e) (md : ∀ n, Measurable (d n)) (me : Measurable e)
    (bd : ∀ n, ∀ᵐ x ∂μ, d n x ∈ AngularCorner.triangle) (be : ∀ᵐ x ∂μ, e x ∈ AngularCorner.triangle)
    (l : P →L[ℝ] ℝ) (φ : P → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun n => ∫ x, φ x * l (d n x) ∂μ) atTop (𝓝 (∫ x, φ x * l (e x) ∂μ)) := by
  have bound {x : P} (hx : x ∈ AngularCorner.triangle) : |l x| ≤ ‖l‖ * 1 := by
    rw [← Real.norm_eq_abs]
    apply (l.le_opNorm x).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (AngularDomination.bounds_of_mem hx).1 (AngularDomination.bounds_of_mem hx).2
  exact WeakTests.extend (f := fun n x => l (d n x)) (g := fun x => l (e x))
    (fun n => l.continuous.measurable.comp (md n)) (l.continuous.measurable.comp me)
    (fun n => (bd n).mono fun _ hx => bound hx) (be.mono fun _ hx => bound hx)
    (fun _ hc hs => smooth hu hv lim hd he l hc hs) φ hφ

end
end DiamondDimerizationEntropy.LogWeak
