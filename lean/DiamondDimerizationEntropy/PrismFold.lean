module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismFold.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismCompact

/-! Tile averages used to estimate the free action. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Topology OpenRouting
open PairGraph (Tilt domain vol entropy entropy_continuous)
open scoped BigOperators
noncomputable section

variable {m T R d H P : ℕ} {σ : ℕ → Bool}
  {A : Rows} {B : ℕ → Raw → Tilt}

theorem has_average (σ : ℕ → Bool) (T R d : ℕ) (A : Rows) :
    ∃ B, Averaged σ T R d A B := by
  exact spread σ (fun i j =>
    (∑ y : Tile d, A (level i y) (pos σ i y) false j) / vol d) d


def penalty (B : ℕ → Raw → Tilt) := fun k p => charge (B k p)

end
end DiamondDimerizationEntropy.Prism
