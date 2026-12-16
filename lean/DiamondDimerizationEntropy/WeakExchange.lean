module

/- Adapted from ice-residual-entropy/lean/IceEntropy/WeakExchange.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.WeakEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage of a comparison on changing sets to a weak limit. The
characteristic functions stabilize pointwise. The bounded sequence of
old energies need not converge pointwise, or even in measure. -/

@[expose] public section
namespace DiamondDimerizationEntropy.WeakExchange
open MeasureTheory Filter Topology Set WeakEnergy
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure X}
  {f : ℕ → X → E} {g e : X → E} {S : Set E} {L : E → ℝ}
  {A : ℕ → Set X} {B : Set X} {w : X → ℝ}

theorem vary (hs : IsCompact S) (cl : Continuous L)
    (mf : ∀ n, Measurable (f n)) (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S)
    (iw : Integrable w μ) (ma : ∀ n, MeasurableSet (A n)) (mb : MeasurableSet B)
    (eq : ∀ x, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ B) :
    Tendsto (fun n => value μ L (f n) ((A n).indicator w) -
      value μ L (f n) (B.indicator w)) atTop (𝓝 0) := by
  classical
  obtain ⟨D,hd⟩ := hs.exists_bound_of_continuousOn cl.continuousOn
  let r (n : ℕ) (x : X) := (A n).indicator w x * L (f n x) - B.indicator w x * L (f n x)
  have ia (n) := WeakEnergy.integrable hs cl (mf n) (hf n) (iw.indicator (ma n))
  have ib (n) := WeakEnergy.integrable hs cl (mf n) (hf n) (iw.indicator mb)
  have m (n) : AEStronglyMeasurable (r n) μ := ((ia n).sub (ib n)).aestronglyMeasurable
  have dom (n) : ∀ᵐ x ∂μ, ‖r n x‖ ≤ ‖w x‖ * D := by
    filter_upwards [hf n] with x hx
    have h := hd _ hx
    have h₀ := (norm_nonneg _).trans h
    have le := mul_le_mul_of_nonneg_left h (norm_nonneg (w x))
    unfold r
    rw [indicator_apply,indicator_apply]
    split <;> split <;>
      simp only [zero_mul,sub_zero,sub_self,zero_sub,norm_neg,norm_mul,norm_zero] <;>
      first | exact le | exact mul_nonneg (norm_nonneg _) h₀
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => r n x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [eq x] with n hn
    simp [r,indicator_apply,hn]
  have ht := tendsto_integral_of_dominated_convergence _ m (iw.norm.mul_const D) dom lim
  rw [integral_zero] at ht
  apply ht.congr
  intro n
  exact integral_sub (ia n) (ib n)

variable [NormedSpace ℝ E]

theorem comparison (hs : IsCompact S) (cl : Continuous L) (cv : ConvexOn ℝ S L)
    (mg : Measurable g) (hg : ∀ᵐ x ∂μ, g x ∈ S) (mf : ∀ n, Measurable (f n))
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S) (wk : Weak μ f g)
    (me : Measurable e) (he : ∀ᵐ x ∂μ, e x ∈ S)
    (iw : Integrable w μ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (ma : ∀ n, MeasurableSet (A n)) (mb : MeasurableSet B)
    (eq : ∀ x, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ B)
    (test : ∀ᶠ n in atTop,
      value μ L (f n) ((A n).indicator w) ≤ value μ L e ((A n).indicator w)) :
    value μ L g (B.indicator w) ≤ value μ L e (B.indicator w) := by
  classical
  have h₁ := vary hs cl mf hf iw ma mb eq
  have h₂ := vary hs cl (fun _ => me) (fun _ => he) iw ma mb eq
  have pos : ∀ᵐ x ∂μ, 0 ≤ B.indicator w x := by
    filter_upwards [hw] with x hx
    rw [indicator_apply]
    split <;> simp [hx]
  by_contra! hlt
  let δ := (value μ L g (B.indicator w)-value μ L e (B.indicator w))/3
  have hd : 0 < δ := by unfold δ; linarith
  have lsc := lower hs cl cv mg hg mf hf wk (iw.indicator mb) pos hd
  obtain ⟨n,hk,hn,hf',he'⟩ := (test.and (lsc.and
    ((h₁.eventually_const_lt (neg_lt_zero.mpr hd)).and (h₂.eventually_lt_const hd)))).exists
  unfold δ at hn hf' he'
  linarith

end
end DiamondDimerizationEntropy.WeakExchange
