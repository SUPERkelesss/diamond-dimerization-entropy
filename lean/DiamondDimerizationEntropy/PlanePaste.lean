module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlanePaste.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneLattice
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Set LogGeometry SlabIntegral
noncomputable section

def glue (D : Set P) (U V : P → ℝ) : P → ℝ := by
  classical exact D.piecewise V U

variable {D : Set P} {U V : P → ℝ} {p : P} {a b : ℝ}

theorem glue_of_mem (h : p ∈ D) : glue D U V p = V p := by
  simp [glue,h]

theorem glue_of_notMem (h : p ∉ D) : glue D U V p = U p := by
  simp [glue,h]

private theorem line_bound (eq : EqOn U V (frontier D)) (f : ℝ → P) (hf : Continuous f)
    (hu : ∀ x y, |U (f x)-U (f y)| ≤ a*|x-y|)
    (hv : ∀ x y, |V (f x)-V (f y)| ≤ a*|x-y|) (x y : ℝ) :
    |glue D U V (f x)-glue D U V (f y)| ≤ a*|x-y| := by
  have cross (s t : ℝ) (hs : f s ∈ D) (ht : f t ∉ D) :
      |V (f s)-U (f t)| ≤ a*|s-t| := by
    obtain ⟨r,hr,h₁,h₂⟩ := isPreconnected_closed_iff.mp
      (show IsPreconnected (uIcc s t) from isPreconnected_uIcc)
      (f ⁻¹' closure D) (f ⁻¹' closure Dᶜ)
      (isClosed_closure.preimage hf) (isClosed_closure.preimage hf)
      (fun z _ => (em (f z ∈ D)).imp (fun h => subset_closure h)
        (fun h => subset_closure (show f z ∈ Dᶜ from h)))
      ⟨s,left_mem_uIcc,subset_closure hs⟩
      ⟨t,right_mem_uIcc,subset_closure (show f t ∈ Dᶜ from ht)⟩
    have he : U (f r) = V (f r) := eq (by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨h₁,h₂⟩)
    have hadd : |s-r| + |r-t| = |s-t| := by
      rcases mem_uIcc.mp hr with ⟨h,k⟩ | ⟨h,k⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr k),
          abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr (h.trans k))]
        linarith
    refine (abs_sub_le _ (V (f r)) _).trans ?_
    rw [← hadd,mul_add]
    exact add_le_add (hv s r) (he ▸ hu r t)
  by_cases hx : f x ∈ D <;> by_cases hy : f y ∈ D
  · rw [glue_of_mem hx,glue_of_mem hy]; exact hv x y
  · rw [glue_of_mem hx,glue_of_notMem hy]; exact cross x y hx hy
  · rw [glue_of_notMem hx,glue_of_mem hy,abs_sub_comm,abs_sub_comm x y]
    exact cross y x hy hx
  · rw [glue_of_notMem hx,glue_of_notMem hy]; exact hu x y

theorem Lip.glue (hu : Lip a b U) (hv : Lip a b V) (eq : EqOn U V (frontier D)) :
    Lip a b (PlaneClass.glue D U V) := by
  exact ⟨fun s t z => line_bound eq (fun x => (x,z)) (by fun_prop)
    (fun x y => hu.x x y z) (fun x y => hv.x x y z) s t,
    fun x s t => line_bound eq (fun z => (x,z)) (by fun_prop) (hu.z x) (hv.z x) s t⟩

theorem cost_eq_contact (L : P → ℝ) (hu : Lip a b U) (hv : Lip a b V) :
    ∀ᵐ p ∂μ, U p = V p → cost L U p = cost L V p := by
  filter_upwards [slope_contact (hu.min hv) hu inf_le_left,
    slope_contact (hu.min hv) hv inf_le_right] with p h k
  intro e
  exact congrArg L ((h (min_eq_left e.le)).symm.trans (k (min_eq_right e.ge)))

end
end DiamondDimerizationEntropy.PlaneClass
