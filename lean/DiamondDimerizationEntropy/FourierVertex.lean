module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FourierVertex.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ColorVertex
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! Vertex weights for marks and for incoming bits. -/

@[expose] public section

namespace DiamondDimerizationEntropy.FourierVertex

open ColorVertex Finset
noncomputable section

def ice (x : Ports) : ℝ := if (univ.filter fun i => x i).card = 1 then 1 else 0

/-- Incoming bit counts at U, respectively V. -/
def demand (side : Bool) : ℕ := if side then 1 else 3

def single (side : Bool) (x : Ports) : ℝ :=
  if (univ.filter fun i => x i).card = demand side then 1 else 0

end
end DiamondDimerizationEntropy.FourierVertex
