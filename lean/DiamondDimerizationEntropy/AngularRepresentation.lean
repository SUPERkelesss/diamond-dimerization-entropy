module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularRepresentation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularAdjoint
public import DiamondDimerizationEntropy.IntervalIndicators
public import DiamondDimerizationEntropy.SimpleExtension
public import DiamondDimerizationEntropy.PointwiseSupport
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The two densities inferred from the angular functionals.
The second is the derivative of the primitive of G. Adding a constant
to that primitive recovers the first, by a triangle integral. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularRepresentation
open MeasureTheory Set IntervalDensity AngularPrimitive PointwiseSupport
noncomputable section

variable {u v D : ℝ} {F G : Functional} {g : ℝ → ℝ}

structure Pair (F G : Functional) (u v D : ℝ) (k g : ℝ → ℝ) : Prop where
  continuous : Continuous k
  measurable : Measurable g
  integrable : IntegrableOn g (Icc u v)
  bounded : ∀ᵐ x ∂volume.restrict (Icc u v), |g x| ≤ D
  first : Represents u v F k
  second : Represents u v G g
  increments : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, k t-k s = ∫ y in s..t, g y

theorem pair (huv : u < v) (hD : 0 ≤ D)
    (identity : ∀ f, Measurable f → BoundedOn u v f →
      (∫ x in Icc u v, f x) = 0 → F f = -G (primitive u f))
    (hg : Dominated G u v D) :
    ∃ k g : ℝ → ℝ, Pair F G u v D k g := by
  let g := deriv (K G u)
  have ig : IntegrableOn g (Icc u v) := IntervalIndicators.deriv_integrable hg huv.le hD
  have gg : Represents u v G g := fun _ mf bf =>
    SimpleExtension.extend hg hD ig (fun _ ha =>
      IntervalIndicators.representation_indicator hg huv hD ha) mf bf
  obtain ⟨c,hc⟩ := AngularAdjoint.representation huv identity ig gg
  let clip (s : ℝ) := max u (min v s)
  have cc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have cm (x : ℝ) : clip x ∈ Icc u v := ⟨le_max_left _ _,max_le huv.le (min_le_left _ _)⟩
  have ce (x : ℝ) (hx : x ∈ Icc u v) : clip x = x := by
    unfold clip; rw [min_eq_right hx.2,max_eq_right hx.1]
  let k (s : ℝ) := c-K G u v + K G u (clip s)
  have lip := IntervalDensity.lipschitz hg hD
  have ck : Continuous k :=
    continuous_const.add (lip.continuousOn.comp_continuous cc cm)
  have delta (s t : ℝ) (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) (hst : s ≤ t) :
      K G u t - K G u s = ∫ x in Icc s t, g x := by
    rw [← increment hg hs.1 hst ht.2,representation hg hD hs.1 hst ht.2]
  refine ⟨k,g,ck,measurable_deriv _,ig,?_,?_,gg,?_⟩
  · have hi : ∀ᵐ s ∂volume.restrict (Icc u v), s ∈ Ioo u v := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi] with s hs
    have hl := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) lip
    rwa [Real.norm_eq_abs] at hl
  · intro f mf bf
    rw [hc f mf bf]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    unfold k
    rw [ce s hs,← delta s v hs ⟨huv.le,le_rfl⟩ hs.2]
    ring
  · intro s hs t ht
    unfold k
    rw [ce s hs,ce t ht,add_sub_add_left_eq_sub]
    rcases le_total s t with h|h
    · rw [delta s t hs ht h,intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]
    · rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,
        ← integral_Icc_eq_integral_Ioc, ← delta t s ht hs h,neg_sub]

end
end DiamondDimerizationEntropy.AngularRepresentation
