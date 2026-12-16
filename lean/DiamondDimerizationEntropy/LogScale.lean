module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogScale.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogStability
public import DiamondDimerizationEntropy.LogCoordinates

/-! Local minimizers near the origin can be tested on any fixed
logarithmic rectangle after sufficiently large dilation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogScale
open Set Real Filter Topology MeasureTheory LogGeometry LogLocal
open SlabIntegral LogTranslate LogCoordinates LogStability AngularDomination
noncomputable section

variable {K : Set P} {U : P → ℝ} {d : LogGeometry.Field} {L : P → ℝ}

def scale (k : ℝ) (U : P → ℝ) (p : P) := exp k * U (shift k p)

theorem smooth (k : ℝ) : ContDiff ℝ 1 (shift k) :=
  contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)

theorem lip (k : ℝ) (hl : LocallyLipschitz U) : LocallyLipschitz (scale k U) :=
  lip_mul (LocallyLipschitz.const _) (hl.comp (smooth k).locallyLipschitz)

theorem admissible (k : ℝ) (h : Admissible U d) :
    Admissible (scale k U) (d ∘ shift k) :=
  ⟨lip k h.1,h.2.1.comp (preserving k).measurable,gradient_shift k h.2.2.1,
    ae_shift k h.2.2.2⟩

@[simp] theorem cancel (k : ℝ) (x : P) : shift (-k) (shift k x) = x := by
  simp [shift]

@[simp] theorem cancel' (k : ℝ) (x : P) : shift k (shift (-k) x) = x := by
  simp [shift]

theorem embedded (k : ℝ) : MeasurableEmbedding (shift k) := by
  have he : shift k = (Homeomorph.addRight ((0,-k) : P) : P → P) := by
    funext p
    change (p.1,p.2-k) = (p.1+0,p.2+ -k)
    simp [sub_eq_add_neg]
  rw [he]
  exact Homeomorph.measurableEmbedding _

theorem minimizes (k : ℝ) (h : Minimizes L (shift k '' K) d) :
    Minimizes L K (d ∘ shift k) := by
  rintro z ⟨mz,W,sub,lw,dw⟩ hz
  have ht : LogClamp.TestOn (shift k '' K) (z ∘ shift (-k)) := by
    refine ⟨mz.comp (preserving _).measurable,scale (-k) W,?_,lip _ lw,gradient_shift _ dw⟩
    intro p hp
    exact ⟨shift (-k) p,sub (fun e => hp (by simp [scale,e])),cancel' k p⟩
  have h₁ := h _ ht (by
    filter_upwards [ae_shift (-k) hz] with x hx
    simpa only [Function.comp_apply,cancel'] using hx)
  rw [← (preserving k).integral_comp (embedded k)] at h₁
  have he (x : P) : ReserveIntegral.change L weight d (z ∘ shift (-k)) (shift k x) =
      exp (-2*k) * ReserveIntegral.change L weight (d ∘ shift k) z x := by
    simp only [ReserveIntegral.change,Function.comp_apply,cancel,weight]
    change exp (2*(x.2-k))*_ = _
    rw [show 2*(x.2-k) = -2*k+2*x.2 by ring,exp_add,mul_assoc]
  simp only [he,integral_const_mul] at h₁
  exact nonneg_of_mul_nonneg_right h₁ (exp_pos _)

theorem coordinates (k : ℝ) (p : P) :
    toPlane (shift k p) = exp (-k) • toPlane p := by
  ext <;> simp only [toPlane,shift,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    sub_eq_add_neg,exp_add] <;> ring

theorem small {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hs : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, toPlane '' (shift (k n) '' K) ⊆ Metric.ball 0 r := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn toPlane_lip.continuous.continuousOn
  have hl := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hk)).mul_const M
  rw [zero_mul] at hl
  filter_upwards [hl.eventually_lt_const hr] with n hn
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [Metric.mem_ball,dist_zero_right,coordinates,norm_smul,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hM _ hx) (exp_pos _).le).trans_lt hn

theorem expanding {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {r : ℝ} (hr : 0 < r)
    (local_min : ∀ K : Set P, IsCompact K → toPlane '' K ⊆ Metric.ball 0 r →
      Minimizes L K d) : Expanding L (fun n => d ∘ shift (k n)) := by
  intro K hs
  filter_upwards [small hk hs hr] with n hn
  exact minimizes _ (local_min _ (hs.image (smooth _).continuous) hn)

end
end DiamondDimerizationEntropy.LogScale
