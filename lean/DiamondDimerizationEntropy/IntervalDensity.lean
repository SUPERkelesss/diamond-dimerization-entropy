module

/- Adapted from ice-residual-entropy/lean/IceEntropy/IntervalDensity.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-! A primitive for a functional dominated by the local L¹ norm.
The representation below concerns interval indicators only. -/

@[expose] public section
namespace DiamondDimerizationEntropy.IntervalDensity
open MeasureTheory Set
open scoped NNReal
noncomputable section

abbrev Functional := (ℝ → ℝ) →ₗ[ℝ] ℝ

def Dominated (G : Functional) (u v D : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∃ M : ℝ, ∀ x ∈ Icc u v, |g x| ≤ M) →
    |G g| ≤ D * ∫ x in Icc u v, |g x|

def K (G : Functional) (u x : ℝ) : ℝ :=
  G ((Icc u x).indicator (fun _ => 1))

variable {G : Functional} {u v D l r : ℝ} (h : Dominated G u v D)

include h

theorem interval_bound (hl : u ≤ l) (hlr : l ≤ r) (hr : r ≤ v) :
    |G ((Icc l r).indicator (fun _ => 1))| ≤ D*(r-l) := by
  let g : ℝ → ℝ := (Icc l r).indicator (fun _ => 1)
  have eq : (fun x => |g x|) = g := by
    funext x
    by_cases hx : x ∈ Icc l r <;> simp [g,hx]
  have hb := h g (measurable_const.indicator measurableSet_Icc)
    ⟨1,fun x _ => by by_cases hx : x ∈ Icc l r <;> simp [g,hx]⟩
  rw [eq] at hb
  unfold g at hb
  rw [setIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_right
    (Icc_subset_Icc hl hr),setIntegral_const,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),smul_eq_mul,mul_one] at hb
  exact hb

theorem increment (hl : u ≤ l) (hlr : l ≤ r) (hr : r ≤ v) :
    G ((Icc l r).indicator (fun _ => 1)) = K G u r - K G u l := by
  have hz : G ((Icc l l).indicator (fun _ => 1)) = 0 := by
    have hh := interval_bound h hl le_rfl (hlr.trans hr)
    simpa using hh
  have hi : (Icc l r).indicator (fun _ => (1:ℝ)) =
      (Icc u r).indicator (fun _ => 1) - (Icc u l).indicator (fun _ => 1) +
      (Icc l l).indicator (fun _ => 1) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,indicator,mem_Icc]
    split_ifs <;> grind
  rw [hi,map_add,map_sub,hz,add_zero]
  rfl

theorem lipschitz (hD : 0 ≤ D) : LipschitzOnWith ⟨D,hD⟩ (K G u) (Icc u v) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simp only [Real.dist_eq]
  change |K G u x - K G u y| ≤ D * |x - y|
  rcases le_total x y with he|he
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr he),
      ← increment h hx.1 he hy.2]
    exact interval_bound h hx.1 he hy.2
  · rw [abs_of_nonneg (sub_nonneg.mpr he),← increment h hy.1 he hx.2]
    exact interval_bound h hy.1 he hx.2

theorem representation (hD : 0 ≤ D) (hl : u ≤ l) (hlr : l ≤ r) (hr : r ≤ v) :
    G ((Icc l r).indicator (fun _ => 1)) = ∫ x in Icc l r, deriv (K G u) x := by
  have ha : AbsolutelyContinuousOnInterval (K G u) l r := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨D,hD⟩)
    rw [uIcc_of_le hlr]
    exact (lipschitz h hD).mono (Icc_subset_Icc hl hr)
  rw [increment h hl hlr hr,← ha.integral_deriv_eq_sub,intervalIntegral.integral_of_le hlr,
    integral_Icc_eq_integral_Ioc]

end
end DiamondDimerizationEntropy.IntervalDensity
