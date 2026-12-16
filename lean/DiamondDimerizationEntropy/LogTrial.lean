module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogTrial.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
public import DiamondDimerizationEntropy.LogError

/-!
The angular variation is the gradient of a genuine compactly supported
locally Lipschitz scalar test. The radial cutoff makes it vanish at both
ends of the log-height range.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.LogTrial
open Set MeasureTheory Real LogGeometry SlabIntegral LogCutoff ZeroPrimitive
noncomputable section

def height (u v : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : P) :=
  exp (-x.2) * chi n x.2 * test u v f x.1

variable {u v D : ℝ} {f : ℝ → ℝ}

theorem gradient (n : ℕ) (mf : Measurable f) (hf : ∀ x ∈ Icc u v, |f x| ≤ D) :
    IsGradient (height u v n f) (LogError.lift u v n f) := by
  have H : ∀ᵐ x ∂μ, HasDerivAt (test u v f) (centered u v f x.1) x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ZeroPrimitive.ae_deriv mf hf)
  have T : ∀ᵐ x ∂μ, HasDerivAt (chi n) (LogCutoff.slope n x.2) x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hasDerivAt_ae n)
  filter_upwards [H,T] with x hx ht
  have ee : exp x.2 * exp (-2*x.2) = exp (-x.2) := by rw [← exp_add]; ring_nf
  have ex : HasDerivAt (fun t => exp (-t)) (-exp (-x.2)) x.2 := by
    simpa only [id_eq,Pi.neg_apply,mul_neg,mul_one] using (hasDerivAt_id' x.2).neg.exp
  simp only [LogError.lift,height]
  constructor
  · convert hx.const_mul (exp (-x.2) * chi n x.2) using 1
    rw [← mul_assoc,← mul_assoc,ee]
  · convert (ex.mul ht).mul_const (test u v f x.1) using 1
    rw [← ee]
    ring

theorem compact (n : ℕ) (huv : u < v) (mf : Measurable f)
    (hf : ∀ x ∈ Icc u v, |f x| ≤ D) :
    HasCompactSupport (height u v n f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := u) (b := v) |>.prod (isCompact_Icc (a := (0:ℝ)) (b := (n:ℝ)+2)))
  intro x hx
  constructor
  · by_contra hn
    exact hx (by simp [height,ZeroPrimitive.outside huv mf hf hn])
  · by_contra hn
    exact hx (by simp [height,chi_outside n x.2 hn])

theorem admitted (n : ℕ) (huv : u < v) (mf : Measurable f)
    (hf : ∀ x ∈ Icc u v, |f x| ≤ D) (hD : 0 ≤ D) :
    LogError.lift u v n f ∈ compactTests := by
  have l := ZeroPrimitive.lipschitz huv mf hf hD
  have mc : Measurable (centered u v f) :=
    (mf.sub measurable_const).indicator measurableSet_Icc
  have c : ContDiff ℝ 1 (fun x : P => exp (-x.2)) := contDiff_exp.comp contDiff_snd.neg
  have f₁ : ContDiff ℝ 1 (Prod.fst : P → ℝ) := contDiff_fst
  have f₂ : ContDiff ℝ 1 (Prod.snd : P → ℝ) := contDiff_snd
  have h := lip_mul (lip_mul c.locallyLipschitz
    ((LogCutoff.lipschitz n).locallyLipschitz.comp f₂.locallyLipschitz))
    (l.locallyLipschitz.comp f₁.locallyLipschitz)
  refine ⟨?_,height u v n f,compact n huv mf hf,h,gradient n mf hf⟩
  have me : Measurable (fun x : P => exp (-2*x.2)) :=
    (measurable_const.mul measurable_snd).exp
  have mχ : Measurable (fun x : P => chi n x.2) := (measurable_chi n).comp measurable_snd
  have ms : Measurable (fun x : P => LogCutoff.slope n x.2) := (measurable_slope n).comp measurable_snd
  have mt : Measurable (fun x : P => test u v f x.1) := l.continuous.measurable.comp measurable_fst
  have md : Measurable (fun x : P => centered u v f x.1) := mc.comp measurable_fst
  exact ((me.mul mχ).mul md).prodMk
    (me.mul ((mχ.mul ((measurable_fst.mul md).add mt)).sub (ms.mul mt)))

end
end DiamondDimerizationEntropy.LogTrial
