module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogCutoff.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unit ramps around a plateau of length n in the logarithmic coordinate.
The slope representative is zero at all breakpoints, including when n = 0. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogCutoff
open Set MeasureTheory Filter Topology
noncomputable section

def chi (n : ℕ) (l : ℝ) := max 0 (min 1 (min l (n+2-l)))

def slope (n : ℕ) (l : ℝ) : ℝ :=
  if l ∈ Ioo (0:ℝ) 1 then 1 else if l ∈ Ioo ((n:ℝ)+1) (n+2) then -1 else 0

variable (n : ℕ)

theorem nonneg (l : ℝ) : 0 ≤ chi n l := le_max_left _ _

theorem le_one (l : ℝ) : chi n l ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem lipschitz : LipschitzWith 1 (chi n) := by
  have hd : LipschitzWith 1 (fun l : ℝ => (n:ℝ)+2-l) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    simp
  have hm : LipschitzWith 1 (fun l : ℝ => min l ((n:ℝ)+2-l)) := by
    simpa using LipschitzWith.id.min hd
  exact (hm.const_min 1).const_max 0

theorem measurable_chi : Measurable (chi n) := (lipschitz n).continuous.measurable

theorem measurable_slope : Measurable (slope n) :=
  Measurable.ite measurableSet_Ioo measurable_const
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const)

theorem abs_slope (l : ℝ) : |slope n l| ≤ 1 := by
  unfold slope
  split_ifs <;> norm_num

theorem left {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) : chi n l = l := by
  rw [chi,min_eq_left (by linarith [hl.2, Nat.cast_nonneg (α := ℝ) n] :
    l ≤ (n:ℝ)+2-l),min_eq_right hl.2,max_eq_right hl.1]

theorem plateau {l : ℝ} (hl : l ∈ Icc 1 ((n:ℝ)+1)) : chi n l = 1 := by
  rw [chi,min_eq_left (le_min hl.1 (by linarith [hl.2])),max_eq_right zero_le_one]

theorem right {l : ℝ} (hl : l ∈ Icc ((n:ℝ)+1) (n+2)) : chi n l = n+2-l := by
  rw [chi,min_eq_right (by linarith [hl.1,Nat.cast_nonneg (α := ℝ) n] :
    (n:ℝ)+2-l ≤ l),min_eq_right (by linarith [hl.1]),max_eq_right (sub_nonneg.mpr hl.2)]

theorem chi_outside (l : ℝ) (hl : l ∉ Icc 0 ((n:ℝ)+2)) : chi n l = 0 := by
  unfold chi
  apply max_eq_left
  apply min_le_of_right_le
  rcases not_and_or.mp hl with h|h
  · exact min_le_of_left_le (le_of_not_ge h)
  · exact min_le_of_right_le (sub_nonpos.mpr (le_of_not_ge h))

theorem slope_outside (l : ℝ) (hl : l ∉ Icc 0 ((n:ℝ)+2)) : slope n l = 0 := by
  have h := Nat.cast_nonneg (α := ℝ) n
  simp only [slope,mem_Ioo,mem_Icc] at *
  split_ifs <;> grind

theorem slope_plateau {l : ℝ} (hl : l ∈ Ioo 1 ((n:ℝ)+1)) : slope n l = 0 := by
  simp only [slope,mem_Ioo] at *
  split_ifs <;> grind

theorem hasDerivAt_ae : ∀ᵐ l : ℝ, HasDerivAt (chi n) (slope n l) l := by
  filter_upwards [volume.ae_ne 0,volume.ae_ne 1,volume.ae_ne ((n:ℝ)+1),
    volume.ae_ne ((n:ℝ)+2)] with l h₀ h₁ h₂ h₃
  by_cases hi : l ∈ Icc 0 ((n:ℝ)+2)
  · rcases h₁.lt_or_gt with h|h
    · have hl : l ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hi.1 h₀.symm,h⟩
      rw [slope,ite_eq_left hl]
      exact (hasDerivAt_id' l).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem hl).mono fun _ hx => left n (Ioo_subset_Icc_self hx))
    rcases h₂.lt_or_gt with g|g
    · have hl : l ∈ Ioo 1 ((n:ℝ)+1) := ⟨h,g⟩
      rw [slope_plateau n hl]
      exact (hasDerivAt_const l (1:ℝ)).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem hl).mono fun _ hx => plateau n (Ioo_subset_Icc_self hx))
    · have hl : l ∈ Ioo ((n:ℝ)+1) (n+2) := ⟨g,lt_of_le_of_ne hi.2 h₃⟩
      rw [slope,ite_eq_right (fun he => h.not_gt he.2),ite_eq_left hl]
      exact ((hasDerivAt_id' l).const_sub ((n:ℝ)+2)).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem hl).mono fun _ hx => right n (Ioo_subset_Icc_self hx))
  · rw [slope_outside n l hi]
    exact (hasDerivAt_const l (0:ℝ)).congr_of_eventuallyEq
      ((isClosed_Icc.isOpen_compl.eventually_mem hi).mono fun x hx => chi_outside n x hx)

theorem integrable : Integrable (chi n) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support (chi n) ⊆ Icc 0 ((n:ℝ)+2) from
      fun l hl => by_contra fun hn => hl (chi_outside n l hn))).mp
  exact (lipschitz n).continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem integral : (∫ l, chi n l) = (n:ℝ)+1 := by
  have hn : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : (n:ℝ)+1 ≤ n+2 := by linarith
  have hint (a b : ℝ) : IntervalIntegrable (chi n) volume a b :=
    (lipschitz n).continuous.intervalIntegrable a b
  have h₁ : (∫ l in (0:ℝ)..1, chi n l) = ∫ l in (0:ℝ)..1, l := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ hl => left n hl
  have h₂ : (∫ l in (1:ℝ)..(n:ℝ)+1, chi n l) = ∫ _l in (1:ℝ)..(n:ℝ)+1, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hn]
    exact fun _ hl => plateau n hl
  have h₃ : (∫ l in (n:ℝ)+1..(n:ℝ)+2, chi n l) =
      ∫ l in (n:ℝ)+1..(n:ℝ)+2, (n:ℝ)+2-l := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun _ hl => right n hl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (chi_outside n),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one.trans (hn.trans hs)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 (n+2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 1 (n+1)) (hint (n+1) (n+2)),
    h₁,h₂,h₃,intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun x : ℝ => x) volume ((n:ℝ)+1) (n+2) from
        continuous_id.intervalIntegrable _ _),integral_id,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

end
end DiamondDimerizationEntropy.LogCutoff
