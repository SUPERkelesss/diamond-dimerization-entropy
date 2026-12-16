module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneGradient.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogMin
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith

/-! Physical-plane slopes, with the vertical derivative taken with a minus sign. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularDomination

/-- A coordinate bound used only for compactness and dominated convergence.
The variational domain for dimers is the smaller triangle. -/
def rect (a b : ℝ) := {x : ℝ × ℝ | |x.1| ≤ a ∧ |x.2| ≤ b}

end DiamondDimerizationEntropy.AngularDomination

namespace DiamondDimerizationEntropy.LogLocal
open Set AngularDomination

theorem compact_rect (a b : ℝ) : IsCompact (rect a b) := by
  rw [show rect a b = Icc (-a) a ×ˢ Icc (-b) b by
    ext p; exact and_congr abs_le abs_le]
  exact isCompact_Icc.prod isCompact_Icc

end DiamondDimerizationEntropy.LogLocal

namespace DiamondDimerizationEntropy.PlaneGradient
open MeasureTheory LogGeometry SlabIntegral AngularDomination
noncomputable section

def Grad (U : P → ℝ) (d : LogGeometry.Field) : Prop :=
  ∀ᵐ p ∂μ, HasDerivAt (fun x => U (x,p.2)) (d p).1 p.1 ∧
    HasDerivAt (fun z => U (p.1,z)) (-(d p).2) p.2

def slope (U : P → ℝ) (p : P) : P :=
  (deriv (fun x => U (x,p.2)) p.1, -deriv (fun z => U (p.1,z)) p.2)

variable {U : P → ℝ} {d e : LogGeometry.Field} {a b : ℝ}

theorem measurable_slope (h : LocallyLipschitz U) : Measurable (slope U) := by
  have hs : Continuous (Function.uncurry (fun z x => U (x,z))) :=
    h.continuous.comp continuous_swap
  have ht : Continuous (Function.uncurry (fun x z => U (x,z))) := h.continuous
  exact ((measurable_deriv_with_param hs).comp measurable_swap).prodMk
    (measurable_deriv_with_param ht).neg

theorem grad_slope (h : LocallyLipschitz U) : Grad U (slope U) := by
  filter_upwards [LogMin.ae_diff h] with p hp
  have hx : DifferentiableAt ℝ (fun x => U (x,p.2)) p.1 :=
    hp.comp p.1 (show DifferentiableAt ℝ (fun x => (x,p.2)) p.1 from
      differentiableAt_id.prodMk (differentiableAt_const _))
  have hz : DifferentiableAt ℝ (fun z => U (p.1,z)) p.2 :=
    hp.comp p.2 (show DifferentiableAt ℝ (fun z => (p.1,z)) p.2 from
      (differentiableAt_const _).prodMk differentiableAt_id)
  simp only [slope, neg_neg]
  exact ⟨hx.hasDerivAt,hz.hasDerivAt⟩

theorem Grad.unique (hd : Grad U d) (he : Grad U e) : d =ᵐ[μ] e := by
  filter_upwards [hd,he] with p h g
  exact Prod.ext (h.1.unique g.1) (neg_injective (h.2.unique g.2))

variable (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hx : ∀ x y z, |U (x,z) - U (y,z)| ≤ a*|x-y|)
  (hz : ∀ x z t, |U (x,z) - U (x,t)| ≤ b*|z-t|)

include ha hb hx hz

theorem locally : LocallyLipschitz U := by
  apply LipschitzWith.locallyLipschitz (K := ⟨a+b,add_nonneg ha hb⟩)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,z⟩ ⟨y,t⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change |U (x,z) - U (y,t)| ≤ (a+b)*max |x-y| |z-t|
  rw [add_mul]
  exact (abs_sub_le _ (U (y,z)) _).trans (add_le_add
    ((hx x y z).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ha))
    ((hz y z t).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

theorem slope_mem (p : P) : slope U p ∈ rect a b := by
  have lx : LipschitzWith ⟨a,ha⟩ (fun x => U (x,p.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact hx x y p.2
  have lz : LipschitzWith ⟨b,hb⟩ (fun z => U (p.1,z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z t
    rw [Real.dist_eq, Real.dist_eq]
    exact hz p.1 z t
  simp only [rect, Set.mem_ofPred_eq, slope, norm_neg, ← Real.norm_eq_abs]
  exact ⟨norm_deriv_le_of_lipschitz lx,norm_deriv_le_of_lipschitz lz⟩

end
end DiamondDimerizationEntropy.PlaneGradient
