module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogChain.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogMin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! Equivalence of physical and logarithmic derivatives at a differentiability point. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogChain
open Real LogGeometry
noncomputable section

theorem chain_iff (U : P → ℝ) (p : P)
    (h : DifferentiableAt ℝ U (p.1 * exp p.2, exp p.2)) (d : P) :
    (HasDerivAt (fun s => U (s * exp p.2, exp p.2)) (exp p.2 * d.1) p.1 ∧
      HasDerivAt (fun l => U (p.1 * exp l, exp l)) (exp p.2 * (p.1*d.1-d.2)) p.2) ↔
    (HasDerivAt (fun x => U (x, exp p.2)) d.1 (p.1 * exp p.2) ∧
      HasDerivAt (fun z => U (p.1 * exp p.2, z)) (-d.2) (exp p.2)) := by
  let L := fderiv ℝ U (p.1 * exp p.2, exp p.2)
  let A := L (1,0)
  let B := L (0,1)
  have hL : HasFDerivAt U L (p.1 * exp p.2, exp p.2) := h.hasFDerivAt
  have hx : HasDerivAt (fun x => U (x,exp p.2)) A (p.1 * exp p.2) :=
    hL.comp_hasDerivAt (p.1 * exp p.2) ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (exp p.2)))
  have hz : HasDerivAt (fun z => U (p.1 * exp p.2,z)) B (exp p.2) :=
    hL.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have lin (x z : ℝ) : L (x,z) = x*A + z*B := by
    rw [show (x,z) = x • ((1,0):P) + z • ((0,1):P) by ext <;> simp,
      map_add, map_smul, map_smul]
    rfl
  have hs : HasDerivAt (fun s => U (s * exp p.2, exp p.2)) (exp p.2*A) p.1 := by
    have t := hL.comp_hasDerivAt p.1 (((hasDerivAt_id' p.1).mul_const (exp p.2)).prodMk
      (hasDerivAt_const p.1 (exp p.2)))
    rw [lin, one_mul, zero_mul, add_zero] at t
    exact t
  have hl : HasDerivAt (fun l => U (p.1 * exp l, exp l)) (exp p.2*(p.1*A+B)) p.2 := by
    have t := hL.comp_hasDerivAt p.2 (((hasDerivAt_exp p.2).const_mul p.1).prodMk
      (hasDerivAt_exp p.2))
    rw [lin, show p.1 * exp p.2 * A + exp p.2 * B = exp p.2*(p.1*A+B) by ring] at t
    exact t
  constructor
  · rintro ⟨s,l⟩
    have ha := mul_left_cancel₀ (exp_pos p.2).ne' (hs.unique s)
    have hb := mul_left_cancel₀ (exp_pos p.2).ne' (hl.unique l)
    rw [ha, sub_eq_add_neg] at hb
    exact ⟨ha ▸ hx, (add_left_cancel hb) ▸ hz⟩
  · rintro ⟨x,z⟩
    rw [← hx.unique x, sub_eq_add_neg, ← hz.unique z]
    exact ⟨hs, hl⟩

end
end DiamondDimerizationEntropy.LogChain
