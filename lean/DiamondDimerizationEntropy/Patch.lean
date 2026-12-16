module

public import DiamondDimerizationEntropy.LiftBounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lattice operations on ordinary heights

The measure is restricted to D, but the Lipschitz representatives are
defined on the whole plane. A contact at which the minimum and both
heights are differentiable permits either branch for the minimum.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Patch
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner StripFlux
noncomputable section

structure Admissible (D : Set Pt) (H : Pt → ℝ) (U : Pt → Pt) : Prop where
  lip : LocallyLipschitz H
  meas : Measurable U
  mem : ∀ x, U x ∈ triangle
  grad : ∀ᵐ x ∂μ.restrict D, Grad H x (U x).1 (-(U x).2)

def low (H G : Pt → ℝ) (U V : Pt → Pt) (x : Pt) :=
  if H x ≤ G x then U x else V x

def high (H G : Pt → ℝ) (U V : Pt → Pt) (x : Pt) :=
  if H x ≤ G x then V x else U x

variable {D : Set Pt} {H G F : Pt → ℝ} {U V : Pt → Pt}

lemma line_match {f g : ℝ → ℝ} {x a : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g a x) (hle : ∀ y, f y ≤ g y) (he : f x = g x) : HasDerivAt f a x := by
  have h : IsLocalMax (f-g) x := .of_forall fun y => by
    change f y-g y ≤ f x-g x
    rw [he,sub_self]
    exact sub_nonpos.mpr (hle y)
  have eq := sub_eq_zero.mp (h.hasDerivAt_eq_zero (hf.hasDerivAt.sub hg))
  exact eq ▸ hf.hasDerivAt

lemma grad_match {x : Pt} {p j : ℝ} (hf : DifferentiableAt ℝ H x)
    (hg : Grad G x p j) (hle : ∀ y, H y ≤ G y) (he : H x = G x) : Grad H x p j := by
  exact ⟨line_match (hf.comp (𝕜 := ℝ) x.1
    (show DifferentiableAt ℝ (fun s => (s,x.2)) x.1 from
      differentiableAt_id.prodMk (differentiableAt_const _))) hg.1 (fun _ => hle _) he,
    line_match (hf.comp (𝕜 := ℝ) x.2
    (show DifferentiableAt ℝ (fun s => (x.1,s)) x.2 from
      (differentiableAt_const _).prodMk differentiableAt_id)) hg.2 (fun _ => hle _) he⟩

lemma grad_max {x : Pt} {p j : ℝ} (hf : DifferentiableAt ℝ H x)
    (hg : Grad G x p j) (hle : ∀ y, G y ≤ H y) (he : H x = G x) : Grad H x p j := by
  have h := grad_match (H := -H) (G := -G) hf.neg
    (show Grad (-G) x (-p) (-j) from ⟨hg.1.neg,hg.2.neg⟩)
    (fun y => neg_le_neg (hle y)) (congrArg Neg.neg he)
  simpa only [neg_neg] using (show Grad (- -H) x (- -p) (- -j) from ⟨h.1.neg,h.2.neg⟩)

theorem Admissible.min (h : Admissible D H U) (g : Admissible D G V) :
    Admissible D (fun v => Min.min (H v) (G v)) (low H G U V) := by
  have hl := h.lip.min g.lip
  refine ⟨hl,Measurable.ite (measurableSet_le h.lip.continuous.measurable
    g.lip.continuous.measurable) h.meas g.meas,?_,?_⟩
  · intro v
    unfold low
    split <;> first | exact h.mem _ | exact g.mem _
  · filter_upwards [h.grad,g.grad,ae_restrict_of_ae (LogMin.ae_diff hl)] with v hu hv hd
    unfold low
    split
    · exact grad_match hd hu (fun _ => min_le_left _ _) (min_eq_left ‹_›)
    · exact grad_match hd hv (fun _ => min_le_right _ _) (min_eq_right (le_of_not_ge ‹_›))

theorem Admissible.max (h : Admissible D H U) (g : Admissible D G V) :
    Admissible D (fun v => Max.max (H v) (G v)) (high H G U V) := by
  have hl := h.lip.max g.lip
  refine ⟨hl,Measurable.ite (measurableSet_le h.lip.continuous.measurable
    g.lip.continuous.measurable) g.meas h.meas,?_,?_⟩
  · intro v
    unfold high
    split <;> first | exact h.mem _ | exact g.mem _
  · filter_upwards [h.grad,g.grad,ae_restrict_of_ae (LogMin.ae_diff hl)] with v hu hv hd
    unfold high
    split
    · exact grad_max hd hv (fun _ => le_max_right _ _) (max_eq_right ‹_›)
    · exact grad_max hd hu (fun _ => le_max_left _ _) (max_eq_left (le_of_not_ge ‹_›))

theorem Admissible.midpoint (h : Admissible D H U) (g : Admissible D G V) :
    Admissible D (fun v => (H v+G v)/2) (fun v => mid (U v) (V v)) := by
  have hm : Measurable (fun v => mid (U v) (V v)) :=
    ((h.meas.fst.add g.meas.fst).div_const _).prodMk ((h.meas.snd.add g.meas.snd).div_const _)
  refine ⟨?_,hm,?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact LogGeometry.lip_mul (h.lip.add g.lip) (LocallyLipschitz.const _)
  · intro v
    obtain ⟨a,b,c⟩ := h.mem v
    obtain ⟨d,e,f⟩ := g.mem v
    simp only [triangle,mem_ofPred_eq,mid]
    constructor <;> [linarith;constructor <;> linarith]
  · filter_upwards [h.grad,g.grad] with v hu hv
    refine ⟨(hu.1.add hv.1).div_const 2,?_⟩
    simp only [mid]
    rw [show -(((U v).2+(V v).2)/2) = (-(U v).2 + -(V v).2)/2 by ring]
    exact (hu.2.add hv.2).div_const 2

def value (D : Set Pt) (F : Pt → ℝ) (U : Pt → Pt) := ∫ x in D, F (U x) ∂μ

theorem energy_sum (h : IntegrableOn (fun v => F (U v)) D μ)
    (g : IntegrableOn (fun v => F (V v)) D μ)
    (i : IntegrableOn (fun v => F (low H G U V v)) D μ)
    (j : IntegrableOn (fun v => F (high H G U V v)) D μ) :
    value D F (low H G U V) + value D F (high H G U V) = value D F U + value D F V := by
  unfold value
  rw [← integral_add i j,← integral_add h g]
  apply integral_congr_ae
  filter_upwards with v
  unfold low high
  split <;> simp [add_comm]

end
end DiamondDimerizationEntropy.Patch
