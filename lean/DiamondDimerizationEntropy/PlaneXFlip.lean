module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneXFlip.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneClass
import all DiamondDimerizationEntropy.PlaneGradient
import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open Set MeasureTheory LogGeometry SlabIntegral PlaneGradient AngularDomination
noncomputable section

/-- Reflect the abscissa and reverse the height, preserving the horizontal slope. -/
def xflip (t : ℝ) (U : P → ℝ) (p : P) := -U (t-p.1,p.2)

variable {a b : ℝ} {L U : P → ℝ}

theorem Lip.xflip (h : Lip a b U) (t : ℝ) : Lip a b (xflip t U) := by
  refine ⟨?_,?_⟩
  · intro x y z
    simpa only [PlaneClass.xflip,neg_sub_neg,abs_sub_comm (U (t-y,z)), sub_sub_sub_cancel_left, abs_sub_comm y x] using h.x (t-x) (t-y) z
  intro x y z
  simpa only [PlaneClass.xflip,neg_sub_neg,abs_sub_comm (U (t-x,z))] using h.z (t-x) y z

@[simp] theorem xflip_xflip (t : ℝ) (U : P → ℝ) : xflip t (xflip t U) = U := by
  funext p
  simp [xflip]

theorem slope_xflip (t : ℝ) (U : P → ℝ) (p : P) :
    slope (xflip t U) p = ((slope U (t-p.1,p.2)).1, -(slope U (t-p.1,p.2)).2) := by
  unfold PlaneGradient.slope xflip
  dsimp only
  change (deriv (-(fun x => U (t-x,p.2))) p.1,-deriv (-(fun z => U (t-p.1,z))) p.2) = _
  rw [deriv.neg,deriv.neg,deriv_comp_const_sub (fun x => U (x,p.2)) t p.1,neg_neg]

private def reflX (t : ℝ) : P ≃ᵐ P where
  toFun p := (t-p.1,p.2)
  invFun p := (t-p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_const.sub measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_const.sub measurable_fst).prodMk measurable_snd

private theorem preserve (t : ℝ) : MeasurePreserving (reflX t) μ μ :=
  ((volume : Measure ℝ).measurePreserving_sub_left t).prod (MeasurePreserving.id volume)

variable (mat : Material a b L) (lip : Lip a b U)
  (even : ∀ p ∈ rect a b, L (p.1,-p.2) = L p)
include mat lip even

theorem cost_xflip (t : ℝ) (p : P) :
    cost L (xflip t U) p = cost L U (t-p.1,p.2) := by
  simp only [cost, Function.comp_apply, slope_xflip]
  exact even _ (lip.mem mat.x.le mat.z.le _)

private theorem comp_flip (t : ℝ) : cost L (xflip t U) ∘ reflX t = cost L U := by
  funext p
  change cost L (xflip t U) (t-p.1,p.2) = _
  rw [cost_xflip mat lip even]
  simp

omit mat lip even in
private theorem restrict_flip (l : ℝ) (D : Set ℝ) :
    μ.restrict ((reflX 0) ⁻¹' (Ico (-l) l ×ˢ D)) = μ.restrict (Ico (-l) l ×ˢ D) := by
  have e : (reflX 0) ⁻¹' (Ico (-l) l ×ˢ D) = Ioc (-l) l ×ˢ D := by
    ext p
    change ((-l ≤ 0-p.1 ∧ 0-p.1 < l) ∧ p.2 ∈ D) ↔ ((-l < p.1 ∧ p.1 ≤ l) ∧ p.2 ∈ D)
    rw [zero_sub, neg_le_neg_iff, neg_lt]
    exact and_congr and_comm Iff.rfl
  unfold μ
  rw [e, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set (Ico_ae_eq_Ioc.symm : Ioc (-l) l =ᵐ[volume] Ico (-l) l)]

theorem finite_xflip (l : ℝ) (D : Set ℝ) :
    FiniteCost L (Ico (-l) l ×ˢ D) (xflip 0 U) ↔ FiniteCost L (Ico (-l) l ×ˢ D) U := by
  unfold FiniteCost
  rw [← (preserve 0).integrableOn_comp_preimage (reflX 0).measurableEmbedding,
    comp_flip mat lip even, IntegrableOn, restrict_flip]
  rfl

theorem energy_xflip (l : ℝ) (D : Set ℝ) :
    energy L (Ico (-l) l ×ˢ D) (xflip 0 U) = energy L (Ico (-l) l ×ˢ D) U := by
  unfold energy
  rw [← (preserve 0).setIntegral_preimage_emb (reflX 0).measurableEmbedding]
  change (∫ p in (reflX 0) ⁻¹' (Ico (-l) l ×ˢ D), (cost L (xflip 0 U) ∘ reflX 0) p ∂μ) = _
  rw [comp_flip mat lip even, restrict_flip]

end
end DiamondDimerizationEntropy.PlaneClass
