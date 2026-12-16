module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyRiemann.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneySpectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Filter Topology Finset
noncomputable section

def line (a b t : ℝ) := Real.log (max 1 ‖(a:ℂ)+b*Complex.exp (2*(Real.pi:ℂ)*Complex.I*t)‖)

def mean (a b : ℝ) := ∫ t in (0:ℝ)..1, line a b t

theorem line_continuous (a b : ℝ) : Continuous (line a b) := by
  unfold line
  apply Continuous.log
  · fun_prop
  · intro t
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem uniform_sum (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, f (j / (n:ℝ))) / n) atTop
      (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,near⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) 1)
      hf.continuousOn) (ε/2) (half_pos he)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hn small
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  let p (j : ℕ) := (j:ℝ) / n
  have width (j : ℕ) : p (j+1) - p j = 1 / n := by simp [p,add_div]
  have total : (∑ j ∈ range n, ∫ t in p j..p (j+1), f t) = ∫ t in (0:ℝ)..1, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _)]
    simp [p,pos.ne']
  rw [dist_eq_norm, ← total, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  apply lt_of_le_of_lt (b := ∑ _j ∈ range n, ε/2 * (1/n : ℝ))
  · apply sum_le_sum
    intro j hj
    have h0 : 0 ≤ p j := by unfold p; positivity
    have h1 : p (j+1) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast mem_range.mp hj)
    have hle : p j ≤ p (j+1) := sub_nonneg.mp (by rw [width]; positivity)
    have ec : f (p j) / n = ∫ _t in p j..p (j+1), f (p j) := by
      rw [intervalIntegral.integral_const, width, smul_eq_mul]; ring
    change ‖f (p j) / n - _‖ ≤ _
    rw [ec, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    have aux := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := p j) (b := p (j+1)) (C := ε/2) (f := fun t => f (p j) - f t) (by
        intro t ht
        rw [Set.uIoc_of_le hle] at ht
        rw [← dist_eq_norm]
        apply le_of_lt (near (p j) ⟨h0,hle.trans h1⟩ t ⟨h0.trans ht.1.le,ht.2.trans h1⟩ _)
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact lt_of_le_of_lt ((sub_le_sub ht.2 (le_refl (p j))).trans_eq (width j)) small)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle),width] at aux
  · rw [sum_const,card_range,nsmul_eq_mul]
    convert half_lt_self he using 1
    field_simp

theorem spectrum_limit (a b : ℝ) (N : ℕ → ℕ) [∀ i, NeZero (N i)] (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => Real.log (spectrum (N i) a b) / N i) atTop (𝓝 (mean a b)) := by
  apply Tendsto.congr (f₁ := (fun n : ℕ => (∑ j ∈ range n, line a b (j / (n:ℝ))) / n) ∘ N)
    _ ((uniform_sum _ (line_continuous a b)).comp hN)
  intro i
  simp only [Function.comp_apply,spectrum,Minors.peak]
  rw [Real.log_prod (fun _ _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))),
    ← Fin.sum_univ_eq_sum_range]
  simp [line,eigen,wave,mul_div_assoc]

end
end DiamondDimerizationEntropy.Honey
