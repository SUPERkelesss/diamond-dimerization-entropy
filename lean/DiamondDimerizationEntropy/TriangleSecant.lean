module

public import DiamondDimerizationEntropy.TriangleLines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
namespace DiamondDimerizationEntropy.TriangleHeight
open Set MeasureTheory SlabIntegral Filter Topology LogGeometry AngularCorner PlaneClass PlaneGradient
noncomputable section

variable {U V : P → ℝ} {p q v : P} {b : ℝ}

theorem line_lip (p v : P) : LocallyLipschitz (fun t : ℝ => p + t • v) := by
  apply LipschitzWith.locallyLipschitz (K := ‖v‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_add_left,dist_eq_norm_sub,← sub_smul,norm_smul,dist_eq_norm_sub,
    coe_nnNorm,mul_comm]

theorem Feasible.interior (h : Feasible U) (u : LocallyLipschitz U) (x v : P)
    (a : 0 < x.2) (b : 0 < (x+v).2) : U (x+v) - U x ≤ max v.1 |v.2| := by
  have e := along ((LogMin.ae_diff u).and h) v
  let C := max v.1 |v.2|
  let S := {p : P | p.2 ≤ 0 ∨ (p+v).2 ≤ 0 ∨ U (p+v)-U p ≤ C}
  have c : IsClosed S :=
    (isClosed_le continuous_snd continuous_const).union
      ((isClosed_le (continuous_id.add continuous_const).snd continuous_const).union
       (isClosed_le ((u.continuous.comp (continuous_id.add continuous_const)).sub u.continuous)
          continuous_const))
  have hx : x ∈ S := by
    refine closure_minimal ?_ c (Measure.dense_of_ae e x)
    intro p hp
    change ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ U (p+t • v) ∧
      (0 < (p+t • v).2 → slope U (p+t • v) ∈ triangle) at hp
    change p.2 ≤ 0 ∨ (p+v).2 ≤ 0 ∨ U (p+v)-U p ≤ C
    refine or_iff_not_imp_left.mpr fun h₀ => or_iff_not_imp_left.mpr fun h₁ => ?_
    let f := fun t : ℝ => U (p+t • v)
    have l : LocallyLipschitz f := u.comp (line_lip p v)
    obtain ⟨K,hK⟩ := l.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc (a := (0:ℝ)) (b := 1))
    have ac : AbsolutelyContinuousOnInterval f 0 1 := hK.absolutelyContinuousOnInterval
    have le : deriv f ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun _ => C) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hp] with t ht ht'
      have r : 0 < (p + t • v).2 := by
        change 0 < p.2 + t*v.2
        change ¬ (p.2 + v.2 ≤ 0) at h₁
        have hp := lt_of_not_ge h₀
        have hq := lt_of_not_ge h₁
        rcases le_total 0 v.2 with hv|hv
        · exact add_pos_of_pos_of_nonneg hp (mul_nonneg ht.1 hv)
        nlinarith only [hq,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hv]
      rw [show deriv f t = _ from line_deriv ht'.1]
      exact support (ht'.2 r) v
    have q := intervalIntegral.integral_mono_ae_restrict zero_le_one ac.intervalIntegrable_deriv
      intervalIntegrable_const le
    simpa only [ac.integral_deriv_eq_sub,f,one_smul,zero_smul,add_zero,
      intervalIntegral.integral_const,sub_zero] using q
  exact (hx.resolve_left a.not_ge).resolve_left b.not_ge

theorem Feasible.secant (h : Feasible U) (u : LocallyLipschitz U) : Secant U := by
  intro p q hp hq
  have l (p : P) : Tendsto (fun t : ℝ => U (p+(0,t))) (𝓝[>] 0) (𝓝 (U p)) := by
    have r : Continuous (fun t : ℝ => U (p+(0,t))) :=
      u.continuous.comp (continuous_const.add (continuous_const.prodMk continuous_id))
    have e := r.tendsto 0
    rw [show ((0,0):P) = 0 from rfl,add_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((l q).sub (l p)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have z : p+(0,t)+(q-p) = q+(0,t) := by abel
  have r := h.interior u (p+(0,t)) (q-p) (add_pos_of_nonneg_of_pos hp ht') (by
    rw [z]; exact add_pos_of_nonneg_of_pos hq ht')
  rwa [z] at r

end
end DiamondDimerizationEntropy.TriangleHeight
