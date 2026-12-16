module

public import DiamondDimerizationEntropy.HeightUnique

/-!
# Fluxes in actual rectangles above the inserted segment

All integrals here are unnormalised. In particular, the trace needed
for the sign comparison will be measured by a linear integral of q.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.StripFlux
open Set Filter Topology MeasureTheory SlabIntegral Cylinder
noncomputable section

abbrev rect (a b t : ℝ) := Icc a b ×ˢ Icc (0:ℝ) t
def areaSum (f : Pt → ℝ) (a b t : ℝ) := ∫ v in rect a b t, f v ∂μ

variable {a b c t : ℝ} {H p j : Pt → ℝ}

lemma line {f g : ℝ → ℝ} (hl : LocallyLipschitz f) (hab : a ≤ b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f (g x) x) :
    (∫ x in Icc a b, g x) = f b - f a := by
  obtain ⟨_,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b)) hl.locallyLipschitzOn
  have he : g =ᵐ[volume.restrict (Icc a b)] deriv f :=
    hd.mono fun _ hx => hx.deriv.symm
  rw [integral_congr_ae he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact h.absolutelyContinuousOnInterval.integral_deriv_eq_sub

theorem horizontal (hl : LocallyLipschitz H) (hab : a ≤ b)
    (hi : IntegrableOn p (rect a b t) μ)
    (hd : ∀ᵐ v ∂μ.restrict (rect a b t),
      HasDerivAt (fun x => H (x,v.2)) (p v) v.1) :
    areaSum p a b t = ∫ z in Icc (0:ℝ) t, H (b,z)-H (a,z) := by
  unfold areaSum
  simp only [rect,μ,IntegrableOn,← Measure.prod_restrict] at hd hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    hd)] with z hz
  exact line (hl.comp (show ContDiff ℝ 1 (fun x : ℝ => (x,z)) by fun_prop).locallyLipschitz)
    hab hz

theorem vertical (hl : LocallyLipschitz H) (ht : 0 ≤ t)
    (hi : IntegrableOn j (rect a b t) μ)
    (hd : ∀ᵐ v ∂μ.restrict (rect a b t),
      HasDerivAt (fun z => H (v.1,z)) (-j v) v.2) :
    areaSum j a b t = ∫ x in Icc a b, H (x,0)-H (x,t) := by
  unfold areaSum
  simp only [rect,μ,IntegrableOn,← Measure.prod_restrict] at hd hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hd] with x hx
  have he := line (g := fun z => -j (x,z))
    (hl.comp (show ContDiff ℝ 1 (fun z : ℝ => (x,z)) by fun_prop).locallyLipschitz) ht hx
  rw [integral_neg] at he
  simpa only [neg_neg,neg_sub,Function.comp_apply] using congrArg Neg.neg he

lemma line_const (hab : a ≤ b) (c : ℝ) :
    (∫ _ in Icc a b, c) = (b-a)*c := by
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]

theorem rect_const (hab : a ≤ b) (ht : 0 ≤ t) (d : ℝ) :
    areaSum (fun _ => d) a b t = (b-a)*t*d := by
  have hi : IntegrableOn (fun _ => d) (rect a b t) μ :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold areaSum rect μ
  rw [setIntegral_prod _ hi,line_const ht,line_const hab]
  ring

theorem add (hab : a ≤ b) (hbc : b ≤ c) (hi : IntegrableOn p (rect a c t) μ) :
    areaSum p a c t = areaSum p a b t + areaSum p b c t := by
  have h₁ : IntegrableOn p (rect a b t) μ :=
    hi.mono_set (prod_mono (Icc_subset_Icc_right hbc) (Subset.refl _))
  have h₂ : IntegrableOn p (rect b c t) μ :=
    hi.mono_set (prod_mono (Icc_subset_Icc_left hab) (Subset.refl _))
  simp only [rect,μ,IntegrableOn,← Measure.prod_restrict] at hi h₁ h₂
  unfold areaSum rect μ
  rw [← Measure.prod_restrict,← Measure.prod_restrict,← Measure.prod_restrict,
    integral_prod _ hi, integral_prod _ h₁, integral_prod _ h₂]
  have hl := h₁.integral_prod_left
  have hr := h₂.integral_prod_left
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le hbc]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hl)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr hr)).symm

def VerticalBound (H : Pt → ℝ) : Prop :=
  ∀ x z : ℝ, 0 ≤ z → |H (x,z) - H (x,0)| ≤ z

lemma bound (hl : LocallyLipschitz H) (hb : VerticalBound H) (hab : a ≤ b)
    (ht : 0 ≤ t) (hi : IntegrableOn p (rect a b t) μ)
    (hd : ∀ᵐ v ∂μ.restrict (rect a b t),
      HasDerivAt (fun x => H (x,v.2)) (p v) v.1) :
    t*(H (b,0)-H (a,0))-2*t^2 ≤ areaSum p a b t ∧
      areaSum p a b t ≤ t*(H (b,0)-H (a,0))+2*t^2 := by
  rw [horizontal hl hab hi hd]
  have hc := hl.continuous
  have hf : Continuous (fun z : ℝ => H (b,z)-H (a,z)) := by fun_prop
  have hf' : IntegrableOn (fun z : ℝ => H (b,z)-H (a,z)) (Icc 0 t) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hlo : (∫ _ in Icc (0:ℝ) t, H (b,0)-H (a,0)-2*t) ≤
      ∫ z in Icc (0:ℝ) t, H (b,z)-H (a,z) := by
    apply setIntegral_mono_on (integrableOn_const (s := Icc 0 t) (μ := volume) (by simp))
      hf' measurableSet_Icc
    intro z hz
    linarith [(abs_le.mp (hb b z hz.1)).1,(abs_le.mp (hb a z hz.1)).2,hz.2]
  have hhi : (∫ z in Icc (0:ℝ) t, H (b,z)-H (a,z)) ≤
      ∫ _ in Icc (0:ℝ) t, H (b,0)-H (a,0)+2*t := by
    apply setIntegral_mono_on hf' (integrableOn_const (s := Icc 0 t) (μ := volume) (by simp))
      measurableSet_Icc
    intro z hz
    linarith [(abs_le.mp (hb b z hz.1)).2,(abs_le.mp (hb a z hz.1)).1,hz.2]
  rw [line_const ht] at hlo hhi
  constructor <;> linarith

lemma drop (hl : LocallyLipschitz H) (hab : a ≤ b) (ht : 0 ≤ t)
    (hi : IntegrableOn j (rect a b t) μ)
    (hd : ∀ᵐ v ∂μ.restrict (rect a b t),
      HasDerivAt (fun z => H (v.1,z)) (-j v) v.2)
    (hdrop : ∀ x ∈ Icc a b, 5/12*t ≤ H (x,0)-H (x,t)) :
    (b-a)*(5/12*t) ≤ areaSum j a b t := by
  rw [vertical hl ht hi hd,← line_const hab]
  have hc := hl.continuous
  have hf : Continuous (fun x : ℝ => H (x,0)-H (x,t)) := by fun_prop
  exact setIntegral_mono_on (integrableOn_const (by simp))
    (hf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hdrop

end
end DiamondDimerizationEntropy.StripFlux
