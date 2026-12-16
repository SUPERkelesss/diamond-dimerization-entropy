module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LinearPrimitive.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularPrimitive
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Algebraic extension of the prefix integral. For inputs integrable on the
interval, the output vanishes off it independently of the extension. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LinearPrimitive
open AngularPrimitive MeasureTheory Set
noncomputable section

def domain (u v : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | IntegrableOn f (Icc u v) volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

def localMap (u v : ℝ) : domain u v →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := (Icc u v).indicator (primitive u f.val)
  map_add' f g := by
    funext x
    by_cases hx : x ∈ Icc u v
    · simp only [Pi.add_apply, indicator_of_mem hx, primitive, Submodule.coe_add]
      have hf : IntegrableOn f.val (Icc u v) := f.property
      have hg : IntegrableOn g.val (Icc u v) := g.property
      exact integral_add (hf.mono_set (Icc_subset_Icc_right hx.2))
        (hg.mono_set (Icc_subset_Icc_right hx.2))
    · simp [hx]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ Icc u v <;> simp [hx, primitive, integral_const_mul]

def prefixMap (u v : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  (localMap u v).exists_extend.choose

variable {u v : ℝ} {f : ℝ → ℝ}

theorem eq_indicator (hf : IntegrableOn f (Icc u v)) :
    prefixMap u v f = (Icc u v).indicator (primitive u f) :=
  LinearMap.congr_fun (localMap u v).exists_extend.choose_spec (⟨f, hf⟩ : domain u v)

private theorem integrable (mf : Measurable f) (bf : BoundedOn u v f) :
    IntegrableOn f (Icc u v) := by
  obtain ⟨M,hM⟩ := bf
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top mf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
      rw [Real.norm_eq_abs]; exact hM x hx)

theorem eq_on (mf : Measurable f) (bf : BoundedOn u v f) {x : ℝ} (hx : x ∈ Icc u v) :
    prefixMap u v f x = primitive u f x := by
  rw [eq_indicator (integrable mf bf), indicator_of_mem hx]

theorem bounded (mf : Measurable f) (bf : BoundedOn u v f) :
    BoundedOn u v (prefixMap u v f) := by
  refine ⟨∫ x in Icc u v, |f x|, fun x hx => ?_⟩
  rw [eq_on mf bf hx]
  exact primitive_bound (integrable mf bf) hx

theorem measurable_prefixMap (mf : Measurable f) (bf : BoundedOn u v f) :
    Measurable (prefixMap u v f) := by
  rw [eq_indicator (integrable mf bf)]
  exact (measurable_primitive u mf).indicator measurableSet_Icc

end
end DiamondDimerizationEntropy.LinearPrimitive
