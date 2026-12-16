module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ZeroPrimitive.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-! A global Lipschitz test with a prescribed centered derivative on an interval. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ZeroPrimitive
open MeasureTheory Set Filter
noncomputable section

def mean (u v : ℝ) (f : ℝ → ℝ) := (∫ s in Icc u v, f s) / (v-u)

def centered (u v : ℝ) (f : ℝ → ℝ) :=
  (Icc u v).indicator (fun y => f y - mean u v f)

def test (u v : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ y in u..s, centered u v f y

variable {u v D : ℝ} {f : ℝ → ℝ}
  (huv : u < v) (mf : Measurable f) (hf : ∀ x ∈ Icc u v, |f x| ≤ D)

include mf hf in
theorem integrable : IntegrableOn f (Icc u v) :=
  IntegrableOn.of_bound isCompact_Icc.measure_lt_top mf.aestronglyMeasurable D
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
      rw [Real.norm_eq_abs]; exact hf x hx)

include mf hf in
theorem centered_integrable : Integrable (centered u v f) :=
  ((integrable mf hf).sub (integrableOn_const (C := mean u v f)
    isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc

include mf hf in
theorem ae_deriv : ∀ᵐ s : ℝ, HasDerivAt (test u v f)
    ((Icc u v).indicator (fun y => f y - mean u v f) s) s :=
  (LocallyIntegrable.ae_hasDerivAt_integral
    (centered_integrable mf hf).locallyIntegrable).mono fun _ h => h u

include huv hf in
theorem mean_bound : |mean u v f| ≤ D := by
  have h : ‖∫ x in u..v, f x‖ ≤ D * |v-u| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [Real.norm_eq_abs]
      exact hf x (by rw [uIoc_of_le huv.le] at hx; exact Ioc_subset_Icc_self hx)
  rw [intervalIntegral.integral_of_le huv.le, ← integral_Icc_eq_integral_Ioc,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr huv)] at h
  rw [mean, abs_div, abs_of_pos (sub_pos.mpr huv)]
  exact (div_le_iff₀ (sub_pos.mpr huv)).mpr h

include mf hf in
theorem eq_on {s : ℝ} (hs : s ∈ Icc u v) :
    test u v f s = AngularPrimitive.primitive u f s - (s-u) * mean u v f := by
  rw [test, intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc, centered,
    setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_left
      (Icc_subset_Icc_right hs.2), integral_sub ((integrable mf hf).mono_set
      (Icc_subset_Icc_right hs.2)) (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1),
    smul_eq_mul, AngularPrimitive.primitive]

include huv mf hf

theorem outside {s : ℝ} (hs : s ∉ Icc u v) : test u v f s = 0 := by
  rcases lt_or_ge s u with h | h
  · rw [test, intervalIntegral.integral_symm, intervalIntegral.integral_of_le h.le,
      ← integral_Icc_eq_integral_Ioc, centered, setIntegral_indicator measurableSet_Icc,
      show Icc s u ∩ Icc u v = {u} by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]; constructor
        · exact fun hx => le_antisymm hx.1.2 hx.2.1
        · rintro rfl; exact ⟨⟨h.le, le_rfl⟩, le_rfl, huv.le⟩]
    simp
  · have hv : v ≤ s := le_of_not_ge (fun hv => hs ⟨h,hv⟩)
    rw [test, intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc,
      centered, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc_right hv),
      integral_sub (integrable mf hf) (integrableOn_const isCompact_Icc.measure_lt_top.ne),
      setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le), smul_eq_mul, mean,
      mul_div_cancel₀ _ (sub_pos.mpr huv).ne', sub_self]

theorem lipschitz (hD : 0 ≤ D) :
    LipschitzWith ⟨2*D, by positivity⟩ (test u v f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi := centered_integrable mf hf
  have he : test u v f y + (∫ t in y..x, centered u v f t) = test u v f x :=
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
  rw [Real.dist_eq, Real.dist_eq, ← he, add_sub_cancel_left, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  change ‖centered u v f t‖ ≤ 2*D
  rw [Real.norm_eq_abs, centered]
  by_cases ht : t ∈ Icc u v
  · rw [indicator_of_mem ht]
    exact (abs_sub _ _).trans (by linarith [hf t ht, mean_bound huv hf])
  · rw [indicator_of_notMem ht, abs_zero]; positivity

theorem bound (hD : 0 ≤ D) (s : ℝ) : |test u v f s| ≤ 2*D*(v-u) := by
  by_cases hs : s ∈ Icc u v
  · have hh := (lipschitz huv mf hf hD).dist_le_mul s u
    rw [Real.dist_eq, Real.dist_eq, show test u v f u = 0 by simp [test], sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hs.1)] at hh
    change |test u v f s| ≤ 2*D*(s-u) at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub hs.2 le_rfl) (by positivity))
  · rw [outside huv mf hf hs, abs_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr huv.le)

end
end DiamondDimerizationEntropy.ZeroPrimitive
