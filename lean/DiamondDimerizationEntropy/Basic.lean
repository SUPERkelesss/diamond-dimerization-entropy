module

/- Adapted from ice-residual-entropy/lean/IceEntropy/Basic.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace DiamondDimerizationEntropy
open Finset

/-- Edges are labelled, with endpoints in the two sublattices. -/
structure Network (V E : Type*) where
  ends : E → V × V
  no_loop : ∀ b, (ends b).1 ≠ (ends b).2

namespace Network
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Network V E)

/-- The occupied bonds incident to any atom form a singleton. -/
def Perfect (x : E → Bool) : Prop :=
  ∀ v : V, (univ.filter fun e => x e = true ∧
    ((G.ends e).1 = v ∨ (G.ends e).2 = v)).card = 1

noncomputable def count : ℕ := by
  classical
  exact (univ.filter G.Perfect).card

end Network
end DiamondDimerizationEntropy
