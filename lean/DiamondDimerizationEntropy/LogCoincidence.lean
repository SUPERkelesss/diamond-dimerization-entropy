module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogCoincidence.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogMin
import Mathlib.Tactic.Linarith

/-! Equality of logarithmic gradient representatives on contact sets. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogCoincidence
open MeasureTheory LogGeometry SlabIntegral Real
noncomputable section

variable {U V : P → ℝ} {d e : LogGeometry.Field}

theorem unique (hd : IsGradient U d) (he : IsGradient U e) : d =ᵐ[μ] e := by
  filter_upwards [hd,he] with x hx hy
  have h₁ := mul_left_cancel₀ (exp_ne_zero x.2) (hx.1.unique hy.1)
  have h₂ := mul_left_cancel₀ (exp_ne_zero x.2) (hx.2.unique hy.2)
  rw [h₁] at h₂
  exact Prod.ext h₁ (by linarith only [h₂])

theorem coincidence (hU : LocallyLipschitz U) (hV : LocallyLipschitz V)
    (hd : IsGradient U d) (he : IsGradient V e) :
    ∀ᵐ x ∂μ, U x = V x → d x = e x := by
  have hr := (LogMin.minimum hV hU he hd).2
  rw [show (fun x => min (V x) (U x)) = (fun x => min (U x) (V x)) from
    funext fun _ => min_comm _ _] at hr
  filter_upwards [unique (LogMin.minimum hU hV hd he).2 hr] with x hx
  intro h
  simpa only [ite_eq_left h.le,ite_eq_left h.ge] using hx

theorem zero (hU : LocallyLipschitz U) (hd : IsGradient U d) :
    ∀ᵐ x ∂μ, U x = 0 → d x = 0 := by
  have hz : IsGradient (fun _ => 0) (fun _ => 0) := by
    filter_upwards with x
    simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  exact coincidence hU (LipschitzWith.const _).locallyLipschitz hd hz

theorem add (hd : IsGradient U d) (he : IsGradient V e) :
    IsGradient (U + V) (d + e) := by
  simpa only [sub_neg_eq_add] using LogMin.sub hd (LogMin.neg he)

theorem const_add (hd : IsGradient U d) (c : ℝ) :
    IsGradient (fun x => c + U x) d := by
  filter_upwards [hd] with x hx
  exact ⟨hx.1.const_add c,hx.2.const_add c⟩

end
end DiamondDimerizationEntropy.LogCoincidence

namespace DiamondDimerizationEntropy.LogGeometry.IsGradient
alias add := DiamondDimerizationEntropy.LogCoincidence.add
alias const_add := DiamondDimerizationEntropy.LogCoincidence.const_add
end DiamondDimerizationEntropy.LogGeometry.IsGradient
