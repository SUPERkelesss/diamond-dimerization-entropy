module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogGeometry.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularDomination
public import DiamondDimerizationEntropy.SlabIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Support

/-!
Angular coordinates s=x/z and l=log z. For a height variation U(s,l)
and the increments d in (H_x,-H_z), the identities are
U_s=exp(l)d₁ and U_l=exp(l)(sd₁-d₂). We keep both partial derivatives
as measurable fields, without assigning values on any exceptional set.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.LogGeometry
open MeasureTheory Set Real SlabIntegral
noncomputable section

abbrev P := ℝ × ℝ
abbrev Field := P → P

def IsGradient (U : P → ℝ) (d : Field) : Prop :=
  ∀ᵐ x ∂μ,
    HasDerivAt (fun s => U (s,x.2)) (exp x.2 * (d x).1) x.1 ∧
    HasDerivAt (fun l => U (x.1,l)) (exp x.2 * (x.1*(d x).1-(d x).2)) x.2

theorem lip_mul {f g : P → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x*g x) := by
  have h : ContDiff ℝ 1 (fun p : P => p.1*p.2) := contDiff_fst.mul contDiff_snd
  exact h.locallyLipschitz.comp (hf.prodMk hg)

def compactTests : Submodule ℝ Field where
  carrier := {d | Measurable d ∧ ∃ U, HasCompactSupport U ∧ LocallyLipschitz U ∧ IsGradient U d}
  zero_mem' := by
    have hl : ContDiff ℝ 1 (0 : P → ℝ) := contDiff_const
    refine ⟨measurable_const,0,HasCompactSupport.zero,hl.locallyLipschitz,?_⟩
    filter_upwards with x
    simp only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  add_mem' := by
    rintro d e ⟨md,H,hH,lH,dH⟩ ⟨me,K,hK,lK,dK⟩
    refine ⟨md.add me,H+K,hH.add hK,lH.add lK,?_⟩
    filter_upwards [dH,dK] with x hx hy
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
    rw [mul_add,show exp x.2 * (x.1 * ((d x).1 + (e x).1) - ((d x).2 + (e x).2)) =
      exp x.2*(x.1*(d x).1-(d x).2) + exp x.2*(x.1*(e x).1-(e x).2) by ring]
    exact ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  smul_mem' := by
    rintro c d ⟨md,H,hH,lH,dH⟩
    have hl : ContDiff ℝ 1 (fun _ : P => c) := contDiff_const
    refine ⟨measurable_const.smul md,(fun _ : P => c)*H,hH.mul_left,
      lip_mul hl.locallyLipschitz lH,?_⟩
    filter_upwards [dH] with x hx
    simp only [Pi.mul_apply,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [mul_left_comm,show exp x.2 * (x.1 * (c * (d x).1) - c*(d x).2) =
      c * (exp x.2 * (x.1*(d x).1-(d x).2)) by ring]
    exact ⟨hx.1.const_mul c,hx.2.const_mul c⟩

def weight (x : P) : ℝ := exp (2*x.2)

def base (p q : ℝ → ℝ) (x : P) := (p x.1,q x.1)

end
end DiamondDimerizationEntropy.LogGeometry
