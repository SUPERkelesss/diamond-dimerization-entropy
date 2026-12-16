module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The finite inequality at the reflected interface

X indexes bottom masks and E indexes good exterior patterns.
The conditional kernel restricted to E is subprobability.
The identity for the reflected joint table is an explicit hypothesis
here. Its derivation uses the maximal-entropy argument in the paper.
-/
@[expose] public section

namespace DiamondDimerizationEntropy
namespace Reflection

open Finset
open scoped Classical

variable {X E : Type*} [Fintype X] [Fintype E]

theorem plane_moment
    (p F : X → ℝ) (k Z : E → X → ℝ) (c : E → ℝ) (d : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hf : ∀ x, 0 ≤ F x)
    (hk : ∀ e x, 0 ≤ k e x) (hk1 : ∀ x, ∑ e, k e x ≤ 1)
    (hz : ∀ e x, 0 ≤ Z e x) (hc : ∀ e, 0 ≤ c e) (hd : 0 ≤ d)
    (hsq : ∀ e x, p x * k e x ^ 2 = c e * Z e x ^ 2)
    (hgood : ∀ e, d * (∑ x, Z e x) ≤ ∑ x, Z e x * F x) :
    (d * ∑ x, p x * (∑ e, k e x)) ^ 2 ≤
      (Fintype.card X : ℝ) * ∑ x, p x * F x ^ 2 := by
  have hs (e : E) (x : X) :
      √(p x) * k e x = √(c e) * Z e x := by
    have h := congrArg Real.sqrt (hsq e x)
    rwa [Real.sqrt_mul (hp x), Real.sqrt_sq (hk e x),
         Real.sqrt_mul (hc e), Real.sqrt_sq (hz e x)] at h
  have hroot (x : X) : p x ≤ √(p x) := by
    have h := Real.sq_sqrt (hp x)
    nlinarith [hp x,hp1 x,Real.sqrt_nonneg (p x),mul_nonneg (hp x) (sub_nonneg.mpr (hp1 x))]
  have hrow (e : E) :
      d * (∑ x, p x * k e x) ≤ ∑ x, √(p x) * k e x * F x := by
    calc
      _ ≤ d * ∑ x, √(p x) * k e x := mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hroot x) (hk e x)) hd
      _ = √(c e) * (d * (∑ x, Z e x)) := by
        simp_rw [hs e, ← mul_sum]
        ring
      _ ≤ √(c e) * ∑ x, Z e x * F x :=
        mul_le_mul_of_nonneg_left (hgood e) (Real.sqrt_nonneg _)
      _ = _ := by simp_rw [mul_sum, hs e,mul_assoc]
  have htotal : d * (∑ x, p x * (∑ e, k e x)) ≤ ∑ x, √(p x) * F x := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ e, ∑ x, √(p x) * k e x * F x :=
        sum_le_sum fun e _ => by simpa only [mul_sum] using hrow e
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun x _ => ?_
        rw [← sum_mul,← mul_sum]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hk1 x)) (hf x)
  have nonneg : 0 ≤ d * ∑ x, p x * (∑ e, k e x) :=
    mul_nonneg hd (sum_nonneg fun x _ => mul_nonneg (hp x)
      (sum_nonneg fun e _ => hk e x))
  refine le_trans (pow_le_pow_left₀ nonneg htotal 2) ?_
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset X)
    (fun _ => (1 : ℝ)) (fun x => √(p x) * F x)
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    mul_pow,Real.sq_sqrt (hp _)] using hcs

open MeasureTheory

/-- Average a conditional second-moment bound over an arbitrary exterior
probability space. Only the two first moments must be integrable. -/
theorem average_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β A : Ω → ℝ} {d n : ℝ}
    (hb : Integrable β μ) (ha : Integrable A μ)
    (h : ∀ᵐ o ∂μ, (d * β o)^2 ≤ n * A o) :
    (d * ∫ o, β o ∂μ)^2 ≤ n * ∫ o, A o ∂μ := by
  let t := d * ∫ o, β o ∂μ
  have hl : Integrable (fun o => (2*t*d) * β o - t^2) μ :=
    (hb.const_mul _).sub (integrable_const _)
  have hle : ∀ᵐ o ∂μ, (2*t*d) * β o - t^2 ≤ n * A o := by
    filter_upwards [h] with o ho
    nlinarith [sq_nonneg (d * β o - t)]
  have he := integral_mono_ae hl (ha.const_mul n) hle
  rw [integral_sub (hb.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const,probReal_univ,one_smul] at he
  unfold t at he
  linarith

/-- Integrated version for a measurable family of the finite tables above. -/
theorem integrated_plane_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : Ω → X → ℝ) (F : X → ℝ)
    (k : Ω → E → X → ℝ) (Z : E → X → ℝ) (c : Ω → E → ℝ) (d : ℝ)
    (hp : ∀ᵐ o ∂μ, ∀ x, 0 ≤ p o x ∧ p o x ≤ 1) (hf : ∀ x, 0 ≤ F x)
    (hk : ∀ᵐ o ∂μ, (∀ e x, 0 ≤ k o e x) ∧ (∀ x, ∑ e, k o e x ≤ 1))
    (hz : ∀ e x, 0 ≤ Z e x) (hc : ∀ᵐ o ∂μ, ∀ e, 0 ≤ c o e) (hd : 0 ≤ d)
    (hsq : ∀ᵐ o ∂μ, ∀ e x, p o x * k o e x ^ 2 = c o e * Z e x ^ 2)
    (hgood : ∀ e, d * (∑ x, Z e x) ≤ ∑ x, Z e x * F x)
    (hb : Integrable (fun o => ∑ x, p o x * (∑ e, k o e x)) μ)
    (ha : Integrable (fun o => ∑ x, p o x * F x^2) μ) :
    (d * ∫ o, ∑ x, p o x * (∑ e, k o e x) ∂μ)^2 ≤
      (Fintype.card X : ℝ) * ∫ o, ∑ x, p o x * F x^2 ∂μ := by
  apply average_bound hb ha
  filter_upwards [hp,hk,hc,hsq] with o po ko co sqo
  exact plane_moment (p o) F (k o) Z (c o) d (fun x => (po x).1)
    (fun x => (po x).2) hf ko.1 ko.2 hz co hd sqo hgood

end Reflection
end DiamondDimerizationEntropy
