module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ClosedIce.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FourierVertex
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! A port is marked precisely when its edge belongs to the matching. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ClosedIce
open ColorVertex Finset
noncomputable section

abbrev Routing (N : Type*) := Equiv.Perm (N × Fin 4)

variable {N : Type*}

def send (e : Routing N) : (N → Ports) ≃ (N → Ports) :=
  (Equiv.curry N (Fin 4) Bool).symm.trans
    ((e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry N (Fin 4) Bool))

theorem send_apply (e : Routing N) (x : N → Ports) (v : N) (i : Fin 4) :
    send e x v i = x (e.symm (v,i)).1 (e.symm (v,i)).2 := rfl

variable [Fintype N]

def weight (F : Ports → ℝ) (x : N → Ports) : ℝ := ∏ i, F (x i)

variable [DecidableEq N]

def partition (e : Routing N) (F : Ports → ℝ) : ℝ :=
  ∑ x, weight F x * weight F (send e x)

end
end DiamondDimerizationEntropy.ClosedIce
