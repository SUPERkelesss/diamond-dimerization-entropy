module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FacetStrict.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.FacetStrict

def Shared (x X : ℝ) : Prop := x = X ∧ (x = 0 ∨ x = 1)

/-- Two distinct coordinate positions each fixed to an extreme value.
The extreme values for the two positions may differ. -/
def SameEdge (x y z t X Y Z T : ℝ) : Prop :=
  ((Shared x X ∨ Shared t T) ∧ (Shared y Y ∨ Shared z Z)) ∨
    (Shared x X ∧ Shared t T) ∨ (Shared y Y ∧ Shared z Z)

end DiamondDimerizationEntropy.FacetStrict
