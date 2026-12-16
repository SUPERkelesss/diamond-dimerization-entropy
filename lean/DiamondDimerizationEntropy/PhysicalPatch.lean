module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PhysicalPatch.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogScale
public import DiamondDimerizationEntropy.LogExtension
public import DiamondDimerizationEntropy.LogChain
public import DiamondDimerizationEntropy.LogJacobian
public import DiamondDimerizationEntropy.PlaneGradient
public import DiamondDimerizationEntropy.CoordinateBounds

/-!
Translate a compact physical comparison into a logarithmic test.
The admissible heights are genuine locally Lipschitz functions. The
test functions are extended by zero across the bottom, away from which
they have compact support.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.PhysicalPatch
open MeasureTheory Filter Topology Set LogGeometry LogCoordinates LogLocal
open PlaneGradient SlabIntegral AngularDomination
noncomputable section

def Range (H : P → ℝ) : Prop :=
  ∀ᵐ p ∂μ.restrict upper, slope H p ∈ AngularCorner.triangle

def Near (L : P → ℝ) (H : P → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ K : Set P, IsCompact K → K ⊆ upper → K ⊆ Metric.ball 0 r →
    ∀ V : P → ℝ, LocallyLipschitz V → (∀ p ∉ K, V p = H p) → Range V →
      0 ≤ ∫ p in upper, L (slope V p)-L (slope H p) ∂μ

variable {H : P → ℝ} {L : P → ℝ} {K : Set P}

theorem ae_iff {f : P → Prop} :
    (∀ᵐ p ∂μ.restrict upper, f p) ↔ ∀ᵐ x ∂μ, f (toPlane x) := by
  refine ⟨fun h => toPlane_qmp.ae h,fun h => ?_⟩
  have he : ∀ᵐ p ∂μ.restrict upper, f (toPlane (fromPlane p)) :=
    fromPlane_qmp.ae (p := fun x => f (toPlane x)) h
  filter_upwards [he,ae_restrict_mem open_upper.measurableSet] with x hx hi
  rwa [to_from hi] at hx

theorem gradient (lh : LocallyLipschitz H) :
    IsGradient (H ∘ toPlane) (slope H ∘ toPlane) := by
  have d : ∀ᵐ p ∂μ, DifferentiableAt ℝ H (toPlane p) :=
    ae_iff.mp (ae_restrict_of_ae (LogMin.ae_diff lh))
  have g := grad_slope lh
  unfold Grad at g
  filter_upwards [d,toPlane_qmp.ae (ae_restrict_of_ae g)] with x hx hd
  exact (LogChain.chain_iff _ x hx _).mpr hd

theorem admissible (lh : LocallyLipschitz H) (hr : Range H) :
    Admissible (H ∘ toPlane) (slope H ∘ toPlane) :=
  ⟨lh.comp toPlane_lip,(measurable_slope lh).comp toPlane_qmp.measurable,
    gradient lh,ae_iff.mp hr⟩

theorem transfer (lh : LocallyLipschitz H)
    (opt : ∀ V : P → ℝ, LocallyLipschitz V → (∀ p ∉ toPlane '' K, V p = H p) →
      Range V → 0 ≤ ∫ p in upper, L (slope V p)-L (slope H p) ∂μ)
    (hk : IsCompact K) : Minimizes L K (slope H ∘ toPlane) := by
  rintro z ⟨_,W,sub,lw,dw⟩ hz
  let V := H + LogExtension.extend W
  have lv : LocallyLipschitz V := lh.add (LogExtension.extend_lip hk sub lw)
  have dv := gradient lv
  have ec : V ∘ toPlane = (H ∘ toPlane) + W := by
    change H ∘ toPlane + LogExtension.extend W ∘ toPlane = _
    rw [LogExtension.extend_comp]
  rw [ec] at dv
  have eq := LogCoincidence.unique dv ((gradient lh).add dw)
  have off (p) (hp : p ∉ toPlane '' K) : V p = H p := by
    have h : LogExtension.extend W p = 0 :=
      not_ne_iff.mp (fun hn => hp (LogExtension.support sub hn))
    exact (congrArg (H p + ·) h).trans (add_zero _)
  have hf : Range V := by
    apply ae_iff.mpr
    filter_upwards [eq,hz] with p he hf
    change (slope V ∘ toPlane) p ∈ AngularCorner.triangle
    rwa [he]
  have h := opt V lv off hf
  unfold upper at h
  rw [LogJacobian.integral] at h
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [eq] with p hp
  change weight p * (L ((slope V ∘ toPlane) p) - L ((slope H ∘ toPlane) p)) = _
  rw [hp]
  rfl

theorem expanding (lh : LocallyLipschitz H) (opt : Near L H)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) :
    LogStability.Expanding L (fun n => (slope H ∘ toPlane) ∘ LogTranslate.shift (k n)) := by
  obtain ⟨r,hr,h⟩ := opt
  refine LogScale.expanding hk hr (fun K hc hb => transfer lh (h _
    (hc.image toPlane_lip.continuous) ?_ hb) hc)
  rintro _ ⟨p,_,rfl⟩
  exact toPlane_mem p

end
end DiamondDimerizationEntropy.PhysicalPatch
