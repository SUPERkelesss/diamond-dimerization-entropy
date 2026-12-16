module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowRound.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowCut
public import DiamondDimerizationEntropy.FlowInteger

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (l r : E → V) (b : V → ℝ) (lo hi : E → ℝ)

theorem integral_feasible (hl : lo ≤ hi) (hb : ∑ v, b v = 0)
    (bi : ∀ v, ∃ z : ℤ, b v = z) (li : ∀ e, ∃ z : ℤ, lo e = z)
    (ui : ∀ e, ∃ z : ℤ, hi e = z) (t : ∀ S, 0 ≤ test l r b lo hi S) :
    ∃ f, Fits l r b lo hi f ∧ ∀ e, ∃ z : ℤ, f e = z := by
  obtain ⟨balance,q⟩ := requirements l r hb t
  choose B hB using bi
  choose A hA using li
  choose C hC using ui
  have cap (e : E) : ∃ z : ℤ, (hi-lo) e = z :=
    ⟨C e - A e, by simp [hC,hA]⟩
  have demand (v : V) : ∃ z : ℤ, need r (b-div l r lo) (hi-lo) v = z := by
    refine ⟨B v - (∑ e, ((if l e = v then A e else 0) - (if r e = v then A e else 0))) +
      ∑ e, if r e = v then C e - A e else 0, ?_⟩
    simp only [need, div, Pi.sub_apply, hB, hA, hC, Int.cast_add, Int.cast_sub,
      Int.cast_sum, apply_ite Int.cast, Int.cast_zero]
  obtain ⟨x,hx,gx,eq,xi⟩ :=
    integer l r _ _ (fun e => sub_nonneg.mpr (hl e)) balance q demand cap
  refine ⟨x+lo, restore l r hx gx eq, fun e => ?_⟩
  obtain ⟨z,hz⟩ := xi e
  exact ⟨z+A e, by simp [hz,hA]⟩

theorem rounding (bi : ∀ v, ∃ z : ℤ, b v = z) (li : ∀ e, ∃ z : ℤ, lo e = z)
    (ui : ∀ e, ∃ z : ℤ, hi e = z) {x : E → ℝ} (h : Fits l r b lo hi x) :
    ∃ f, Fits l r b lo hi f ∧ ∀ e, ∃ z : ℤ, f e = z := by
  apply integral_feasible l r b lo hi (h.1.trans h.2.1) _ bi li ui (h.nonnegative l r)
  rw [← h.2.2, total_div_zero]

end DiamondDimerizationEntropy.FlowHall
