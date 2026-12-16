module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ColorVertex.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Four possible edges at a vertex. -/

@[expose] public section

namespace DiamondDimerizationEntropy.ColorVertex

open Finset
noncomputable section

abbrev Ports := Fin 4 → Bool

end
end DiamondDimerizationEntropy.ColorVertex
