module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DiamondSupport.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DiamondMinimum
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination

/-! The vertical response has a supporting line at every mean used
in the localization. The scalar supporting-line argument follows
PlaneSupport in the ice project. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DiamondBackground
open Set PairGraph Prism
noncomputable section
variable {b g ξ u : ℝ}


theorem scalar_support {f : ℝ → ℝ} {l r x : ℝ} (cv : ConvexOn ℝ (Icc l r) f)
    (h : x ∈ Ioo l r) : ∃ c : ℝ, ∀ y ∈ Icc l r, f x + c*(y-x) ≤ f y := by
  let S := (fun z => (f x - f z)/(x-z)) '' Ico l x
  have ne : S.Nonempty := ⟨_,l,⟨le_rfl,h.1⟩,rfl⟩
  have ub (y : ℝ) (hy : y ∈ Icc l r) (hxy : x < y) :
      (f y - f x)/(y-x) ∈ upperBounds S := by
    rintro _ ⟨z,hz,rfl⟩
    exact cv.slope_mono_adjacent ⟨hz.1,(hz.2.trans h.2).le⟩ hy hz.2 hxy
  have bd : BddAbove S := ⟨_,ub r ⟨(h.1.trans h.2).le,le_rfl⟩ h.2⟩
  refine ⟨sSup S, fun y hy => ?_⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have le : (f x - f y)/(x-y) ≤ sSup S := le_csSup bd ⟨y,⟨hy.1,hyx⟩,rfl⟩
    linear_combination (div_le_iff₀ (sub_pos.mpr hyx)).mp le
  · simp
  · linear_combination (le_div_iff₀ (sub_pos.mpr hxy)).mp (csSup_le ne (ub y hy hxy))


theorem residual (b g : ℝ) :
    (reference b g 1 + reference b g 2 - 2*reference b g 0)/3 = rho b g := by
  rw [ref_formula,rho]
  simp
  ring

theorem m_convex (g : ℝ) : ConvexOn ℝ J (fun b => m b g) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy s t hs ht one
  have h := reference_mem hx g
  have k := reference_mem hy g
  have z := mix_mem h k hs ht one
  have e : mix s t (reference x g) (reference y g) 3 = 1/4 + (s*x+t*y) := by
    change s*(1/4+x) + t*(1/4+y) = _
    linarith only [one]
  have l := lower z e g
  have c := entropy_mix h k hs ht one
  simp only [smul_eq_mul]
  refine l.trans ?_
  rw [value x,value y,← residual,← residual]
  unfold charge mix at c ⊢
  linarith only [c,congrArg (fun r => r * bulkP 0) one]

def Supports (b g ξ : ℝ) : Prop := ∀ y ∈ J, m b g + ξ*(y-b) ≤ m y g

theorem support_exists (hb : |b| < 1/4) (g : ℝ) : ∃ ξ, Supports b g ξ := by
  obtain ⟨l,r⟩ := abs_lt.mp hb
  exact scalar_support (m_convex g) (show b ∈ Ioo (-(1/4)) (3/4) from ⟨l,by linarith⟩)

end
end DiamondDimerizationEntropy.DiamondBackground
