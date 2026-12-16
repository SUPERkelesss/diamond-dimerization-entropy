module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularTrace.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularPrimitive
public import DiamondDimerizationEntropy.AngularCorner
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Pointwise representatives of the angular slopes. The choice p=0
repairs the exceptional set without changing any interval integral. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularTrace
open MeasureTheory Set Filter AngularCorner
noncomputable section

variable {h : ℝ → ℝ} {K u v : ℝ} {hK : 0 ≤ K}

theorem derivative (hl : LipschitzWith ⟨K,hK⟩ h) :
    Measurable (deriv h) ∧ (∀ x, |deriv h x| ≤ K) ∧
    ∀ s t, h t - h s = ∫ x in s..t, deriv h x := by
  refine ⟨measurable_deriv h, fun x => ?_, fun s t => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (x₀ := x) hl
  · have ha : AbsolutelyContinuousOnInterval h s t :=
      hl.lipschitzOnWith.absolutelyContinuousOnInterval
    exact ha.integral_deriv_eq_sub.symm

theorem representatives (hl : LipschitzWith 1 h)
    (hae : ∀ᵐ s ∂volume.restrict (Icc u v), (deriv h s,s*deriv h s - h s) ∈ triangle)
    (margin : ∀ s ∈ Icc u v, -1 < h s ∧ h s ≤ 0) :
    ∃ p q : ℝ → ℝ, Measurable p ∧ Measurable q ∧
      (∀ s ∈ Icc u v, (p s,q s) ∈ triangle ∧ s*p s - q s = h s) ∧
      p =ᵐ[volume.restrict (Icc u v)] deriv h ∧
      ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, h t - h s = ∫ x in s..t, p x := by
  classical
  obtain ⟨md,_,ftc⟩ := derivative (K := 1) (hK := zero_le_one) hl
  let j := fun s => s*deriv h s - h s
  let A := {s | (deriv h s,j s) ∈ triangle}
  have mj : Measurable j := (measurable_id.mul md).sub hl.continuous.measurable
  have ma : MeasurableSet A :=
    (measurableSet_le measurable_const md).inter
      ((measurableSet_le (md.add mj) measurable_const).inter
        (measurableSet_le (md.sub mj) measurable_const))
  let p := A.piecewise (deriv h) (fun _ => (0 : ℝ))
  let q := A.piecewise j (fun s => -h s)
  have eq : p =ᵐ[volume.restrict (Icc u v)] deriv h := by
    filter_upwards [hae] with s hs
    exact piecewise_eq_of_mem _ _ _ (show s ∈ A from hs)
  refine ⟨p,q,md.piecewise ma measurable_const,
    mj.piecewise ma hl.continuous.measurable.neg,?_,eq,?_⟩
  · intro s hs
    by_cases he : s ∈ A
    · simp only [p,q,piecewise_eq_of_mem _ _ _ he]
      exact ⟨he,by unfold j; ring⟩
    · simp only [p,q,piecewise_eq_of_notMem _ _ _ he]
      obtain ⟨ha,hb⟩ := margin s hs
      exact ⟨⟨le_rfl,by change 0 + -h s ≤ 1; linarith,by change 0 - -h s ≤ 1; linarith⟩,by ring⟩
  · intro s hs t ht
    rw [ftc]
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [ae_imp_of_ae_restrict eq] with x hx
      intro hst
      exact (hx ⟨hs.1.trans hst.1.le,hst.2.trans ht.2⟩).symm
    · filter_upwards [ae_imp_of_ae_restrict eq] with x hx
      intro hts
      exact (hx ⟨ht.1.trans hts.1.le,hts.2.trans hs.2⟩).symm

end
end DiamondDimerizationEntropy.AngularTrace
