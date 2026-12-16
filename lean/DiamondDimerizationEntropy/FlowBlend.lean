module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowBlend.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section

variable {V E : Type}

def mix (l : E → V) (h f g : E → ℝ) (u v : V → ℝ) (e : E) :=
  h e + u (l e)*(f e-h e) + v (l e)*(g e-h e)

theorem mix_error [Fintype E] [DecidableEq V] (l r : E → V)
    {h f g : E → ℝ} {b : V → ℝ} (u v : V → ℝ) (S : Finset V)
    (dh : div l r h = b) (df : div l r f = b) (dg : div l r g = b) :
    ∑ x ∈ S, (div l r (mix l h f g u v) x - b x) =
      ∑ e, if r e ∈ S then ((u (r e)-u (l e))*(f e-h e) +
        (v (r e)-v (l e))*(g e-h e)) else 0 := by
  let err := fun e => (u (r e)-u (l e))*(f e-h e) + (v (r e)-v (l e))*(g e-h e)
  have point (x : V) : div l r (mix l h f g u v) x - b x =
      ∑ e, if r e = x then err e else 0 := by
    have base : b x = div l r h x + u x*(div l r f x-div l r h x) +
        v x*(div l r g x-div l r h x) := by simp [df,dg,dh]
    rw [base]
    unfold div
    simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases hl : l e = x <;> by_cases hr : r e = x <;>
      simp only [mix,err,hl,hr,↓reduceIte] <;> ring
  simp_rw [point]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_ite_eq _ _ _

theorem mix_box (l : E → V) {h f g c : E → ℝ} {u v : V → ℝ}
    (hl : 0 ≤ h) (hh : h ≤ c) (fl : 0 ≤ f) (fh : f ≤ c)
    (gl : 0 ≤ g) (gh : g ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1) :
    0 ≤ mix l h f g u v ∧ mix l h f g u v ≤ c := by
  have bounds (e : E) : 0 ≤ mix l h f g u v e ∧ mix l h f g u v e ≤ c e := by
    have hw : 0 ≤ 1-(u (l e)+v (l e)) := sub_nonneg.mpr (huv (l e))
    have hu' : 0 ≤ u (l e) := hu _
    have hv' : 0 ≤ v (l e) := hv _
    unfold mix
    constructor
    · linarith only [mul_nonneg hw (show 0 ≤ h e from hl e),
        mul_nonneg hu' (show 0 ≤ f e from fl e),mul_nonneg hv' (show 0 ≤ g e from gl e)]
    · linarith only [mul_le_mul_of_nonneg_left (hh e) hw,
        mul_le_mul_of_nonneg_left (fh e) hu',mul_le_mul_of_nonneg_left (gh e) hv']
  exact ⟨fun e => (bounds e).1,fun e => (bounds e).2⟩

end
end DiamondDimerizationEntropy.FlowHall
