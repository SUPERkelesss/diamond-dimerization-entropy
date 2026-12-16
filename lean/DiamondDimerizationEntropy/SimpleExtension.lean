module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SimpleExtension.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.IntervalDensity
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! From indicator tests to bounded measurable tests on one interval.
The approximants are uniformly bounded even off the interval, where
the original test need not satisfy any bound. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SimpleExtension
open IntervalDensity MeasureTheory Filter Set Topology
noncomputable section

variable {G : Functional} {g : ℝ → ℝ} {u v D : ℝ}

theorem simple {μ : Measure ℝ} (hg : Integrable g μ)
    (hi : ∀ A : Set ℝ, MeasurableSet A →
      G (A.indicator (fun _ => 1)) = ∫ s, A.indicator (fun _ => (1 : ℝ)) s * g s ∂μ)
    (f : SimpleFunc ℝ ℝ) :
    Integrable (fun s => f s * g s) μ ∧ G f = ∫ s, f s * g s ∂μ := by
  classical
  induction f using SimpleFunc.induction with
  | @const c A ha =>
    let e := A.indicator (fun _ => (1 : ℝ))
    let t := SimpleFunc.piecewise A ha (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)
    have ht : (t : ℝ → ℝ) = c • e := by
      funext s
      by_cases h : s ∈ A <;> simp [t,e,SimpleFunc.coe_piecewise,h]
    have he : (fun s => e s * g s) = A.indicator g := by
      funext s
      by_cases h : s ∈ A <;> simp [e,h]
    have em : (fun s => t s * g s) = fun s => c * (e s * g s) := by
      rw [ht]
      funext s
      simp [mul_assoc]
    change Integrable (fun s => t s * g s) μ ∧ G t = ∫ s, t s * g s ∂μ
    rw [em,ht,map_smul,integral_const_mul,smul_eq_mul]
    exact ⟨(show Integrable (fun s => e s * g s) μ from he.symm ▸ hg.indicator ha).const_mul c,
      congrArg (c * ·) (hi A ha)⟩
  | @add f₁ f₂ _ h₁ h₂ =>
    simp only [FunLike.coe_add,Pi.add_apply,add_mul,map_add,h₁.2,h₂.2,integral_add h₁.1 h₂.1]
    exact ⟨h₁.1.add h₂.1,trivial⟩

theorem extend (h : Dominated G u v D) (_hD : 0 ≤ D)
    (hg : IntegrableOn g (Icc u v))
    (hi : ∀ A : Set ℝ, MeasurableSet A →
      G (A.indicator (fun _ => 1)) = ∫ s in Icc u v, A.indicator (fun _ => (1 : ℝ)) s * g s)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ M : ℝ, ∀ s ∈ Icc u v, |f s| ≤ M) :
    G f = ∫ s in Icc u v, f s * g s := by
  obtain ⟨M,hM⟩ := hb
  let μ := volume.restrict (Icc u v)
  have hμ : IsFiniteMeasure μ := by unfold μ; infer_instance
  have ig : Integrable g μ := hg
  let T := Icc (-|M|) |M|
  have hz : (0 : ℝ) ∈ T := abs_le.mp (by rw [abs_zero]; exact abs_nonneg M)
  let F := SimpleFunc.approxOn f hf T 0 hz
  have bd (n : ℕ) (s : ℝ) : |F n s| ≤ |M| :=
    abs_le.mpr (SimpleFunc.approxOn_mem hf hz n s)
  have lim (s) (hs : s ∈ Icc u v) : Tendsto (fun n => F n s) atTop (𝓝 (f s)) :=
    SimpleFunc.tendsto_approxOn hf hz (subset_closure
      (abs_le.mp ((hM s hs).trans (le_abs_self M))))
  have mem : ∀ᵐ s ∂μ, s ∈ Icc u v := ae_restrict_mem measurableSet_Icc
  have repr (n : ℕ) := simple ig hi (F n)
  have right : Tendsto (fun n => ∫ s, F n s * g s ∂μ) atTop (𝓝 (∫ s, f s * g s ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => |M| * ‖g s‖)
      (fun n => (repr n).1.aestronglyMeasurable) (ig.norm.const_mul _) ?_ ?_
    · intro n
      exact Eventually.of_forall fun s => by
        rw [norm_mul,Real.norm_eq_abs (F n s)]
        exact mul_le_mul_of_nonneg_right (bd n s) (norm_nonneg _)
    · exact mem.mono fun s hs => (lim s hs).mul_const _
  have err (n : ℕ) (s : ℝ) (hs : s ∈ Icc u v) : |F n s - f s| ≤ |M| + |M| :=
    (abs_sub _ _).trans (add_le_add (bd n s) ((hM s hs).trans (le_abs_self M)))
  have subm (n : ℕ) : Measurable (⇑(F n) - f) := (F n).measurable.sub hf
  have zero : Tendsto (fun n => ∫ s, |F n s - f s| ∂μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ∫ s, |F n s - f s| ∂μ) atTop (𝓝 (∫ _s, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => |M|+|M|)
        (fun n => (subm n).norm.aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro n
        exact mem.mono fun s hs => by
          rw [Real.norm_eq_abs,abs_abs]
          exact err n s hs
      · filter_upwards [mem] with s hs
        simpa using ((lim s hs).sub_const (f s)).abs
    simpa using ht
  have left : Tendsto (fun n => G (F n)) atTop (𝓝 (G f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have uz := zero.const_mul D
    rw [mul_zero] at uz
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) uz
    rw [Real.dist_eq,← map_sub]
    exact h _ (subm n) ⟨_,err n⟩
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n => (repr n).2)) right

end
end DiamondDimerizationEntropy.SimpleExtension
