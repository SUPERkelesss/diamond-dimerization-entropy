module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SeamPressure.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Norm bounds for the trace of a transfer matrix. -/

public section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DiamondDimerizationEntropy.SeamPressure

noncomputable section
variable {n ι : Type*} [Fintype n] [DecidableEq n]

theorem entry (K : Matrix n n ℝ) (i j : n) : |K i j| ≤ ‖K‖ := by
  let e : EuclideanSpace ℝ n := EuclideanSpace.single j 1
  have h := (PiLp.norm_apply_le
    ((EuclideanSpace.equiv n ℝ).symm (K *ᵥ e.ofLp)) i).trans (K.l2_opNorm_mulVec e)
  simpa [e, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Real.norm_eq_abs, Matrix.col] using h

theorem trace_le (K : Matrix n n ℝ) : K.trace ≤ Fintype.card n * ‖K‖ := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => K i i) ‖K‖
    (fun i _ => (le_abs_self _).trans (entry K i i))
  simpa [Matrix.trace, nsmul_eq_mul] using h

end
end DiamondDimerizationEntropy.SeamPressure
