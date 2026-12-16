module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BoundedRestriction.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularPrimitive
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Restriction to an interval with the genuine supremum norm.
An algebraic retraction makes the operation linear on all functions.
Pointwise agreement is asserted only for bounded restrictions. -/

@[expose] public section
namespace DiamondDimerizationEntropy.BoundedRestriction
open AngularPrimitive Set
open scoped ENNReal
noncomputable section

abbrev E (u v : ℝ) := lp (fun _ : Icc u v => ℝ) ∞

def forget (u v : ℝ) : E u v →ₗ[ℝ] (Icc u v → ℝ) where
  toFun x := ⇑x
  map_add' x y := lp.coeFn_add x y
  map_smul' c x := lp.coeFn_smul c x

def raw (u v : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (Icc u v → ℝ) where
  toFun f x := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restr (u v : ℝ) : (ℝ → ℝ) →ₗ[ℝ] E u v :=
  (forget u v).leftInverse.comp (raw u v)

variable {u v M x : ℝ} {f : ℝ → ℝ}

theorem restr_apply (hf : BoundedOn u v f) (i : Icc u v) :
    restr u v f i = f i := by
  obtain ⟨m,hm⟩ := hf
  have mem : Memℓp (raw u v f) ∞ := by
    apply memℓp_infty
    refine ⟨m,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (Real.norm_eq_abs (f j)).trans_le (hm _ j.property)
  let y : E u v := ⟨raw u v f,mem⟩
  have inj : Function.Injective (forget u v) := fun _ _ h => lp.ext h
  have e : restr u v f = y :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) y
  rw [e]
  rfl

theorem norm_le (hM : 0 ≤ M) (hf : ∀ x ∈ Icc u v, |f x| ≤ M) :
    ‖restr u v f‖ ≤ M := by
  apply lp.norm_le_of_forall_le hM
  intro i
  rw [restr_apply ⟨M,hf⟩,Real.norm_eq_abs]
  exact hf _ i.property

theorem le_norm (hf : BoundedOn u v f) (hx : x ∈ Icc u v) :
    |f x| ≤ ‖restr u v f‖ := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (restr u v f) ⟨x,hx⟩
  rw [restr_apply hf,Real.norm_eq_abs] at h
  exact h

end
end DiamondDimerizationEntropy.BoundedRestriction
