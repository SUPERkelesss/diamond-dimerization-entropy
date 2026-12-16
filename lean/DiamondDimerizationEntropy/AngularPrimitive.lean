module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularPrimitive.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An L¹ estimate from cancellation against primitives of mean-zero tests. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularPrimitive
open MeasureTheory Set Filter
noncomputable section

def primitive (u : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in Icc u x, f y

def BoundedOn (u v : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x ∈ Icc u v, |f x| ≤ M

theorem measurable_primitive (u : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (primitive u f) := by
  let S : Set (ℝ × ℝ) := {p | u ≤ p.2 ∧ p.2 ≤ p.1}
  have hs : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  let g := S.indicator (fun p => f p.2)
  have hg : Measurable g := (hf.comp measurable_snd).indicator hs
  have he : primitive u f = fun x => ∫ y, g (x,y) := by
    funext x
    rw [primitive, ← integral_indicator measurableSet_Icc]
    rfl
  rw [he]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

variable {u v C : ℝ} {F G : (ℝ → ℝ) →ₗ[ℝ] ℝ}

theorem primitive_bound {f : ℝ → ℝ} (hf : IntegrableOn f (Icc u v)) {x : ℝ}
    (hx : x ∈ Icc u v) : |primitive u f x| ≤ ∫ y in Icc u v, |f y| := by
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Icc u x)) f
  simp only [Real.norm_eq_abs] at h
  exact h.trans (setIntegral_mono_set hf.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hy => Icc_subset_Icc_right hx.2 hy))

private theorem const_integral (huv : u < v) (c : ℝ) :
    (∫ _ : ℝ in Icc u v, c) = (v-u)*c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le), smul_eq_mul]

variable (huv : u < v) (hC : 0 ≤ C)
  (hFG : ∀ f, Measurable f → BoundedOn u v f → (∫ x in Icc u v, f x) = 0 →
    F f = -G (primitive u f))
  (hG : ∀ g, Measurable g → ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Icc u v, |g x| ≤ M) →
    |G g| ≤ C * M)

include huv hFG hG

theorem bound (f : ℝ → ℝ) (mf : Measurable f) (bf : BoundedOn u v f) :
    |F f| ≤ (2*C + |F 1|/(v-u)) * ∫ x in Icc u v, |f x| := by
  obtain ⟨M,hM⟩ := bf
  have hf : IntegrableOn f (Icc u v) :=
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top mf.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        rw [Real.norm_eq_abs]; exact hM x hx)
  let L := ∫ x in Icc u v, |f x|
  let c := (∫ x in Icc u v, f x) / (v-u)
  let g := f - c • (1 : ℝ → ℝ)
  have ge (x : ℝ) : g x = f x - c := by simp [g]
  have mg : Measurable g := by
    rw [show g = fun x => f x - c from funext ge]
    exact mf.sub measurable_const
  have bg : BoundedOn u v g := by
    refine ⟨M + |c|, fun x hx => ?_⟩
    rw [ge]
    exact (abs_sub _ _).trans (add_le_add (hM x hx) le_rfl)
  have hp := sub_pos.mpr huv
  have hc : IntegrableOn (fun _ => c) (Icc u v) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hg : IntegrableOn g (Icc u v) := by
    rw [show g = fun x => f x - c from funext ge]
    exact hf.sub hc
  have hz : (∫ x in Icc u v, g x) = 0 := by
    simp_rw [ge]
    rw [integral_sub hf hc, const_integral huv, show c = (∫ x in Icc u v, f x) / (v-u) from rfl,
      mul_div_cancel₀ _ hp.ne', sub_self]
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have ha : |c| ≤ L / (v-u) := by
    rw [show c = (∫ x in Icc u v, f x) / (v-u) from rfl, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (primitive_bound hf (right_mem_Icc.mpr huv.le)) hp.le
  have hsmall : (∫ x in Icc u v, |g x|) ≤ 2*L := by
    have h := integral_mono hg.abs (hf.abs.add hc.abs) (fun x => by
      change |g x| ≤ |f x| + |c|
      rw [ge]
      exact abs_sub _ _)
    simp only [Pi.add_apply] at h
    rw [integral_add hf.abs hc.abs, const_integral huv] at h
    exact h.trans (by change L + (v-u)*|c| ≤ 2*L; linarith [(le_div_iff₀ hp).mp ha])
  have hb := hG _ (measurable_primitive u mg) (2*L) (by positivity)
    (fun _ hx => (primitive_bound hg hx).trans hsmall)
  have he : F f = F g + c * F 1 := by simp [g]
  rw [he, hFG g mg bg hz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  exact (add_le_add hb (mul_le_mul_of_nonneg_right ha (abs_nonneg (F 1)))).trans
    (by unfold L; exact le_of_eq (by ring))

include hC in
theorem exists_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ f, Measurable f → BoundedOn u v f →
    |F f| ≤ D * ∫ x in Icc u v, |f x| :=
  ⟨2*C + |F 1|/(v-u), add_nonneg (by positivity)
    (div_nonneg (abs_nonneg _) (sub_nonneg.mpr huv.le)), bound huv hFG hG⟩

end
end DiamondDimerizationEntropy.AngularPrimitive
