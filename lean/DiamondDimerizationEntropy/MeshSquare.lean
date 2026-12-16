module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSquare.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshRadius

/-! Quantitative finite-depth comparison for a torus of periods
N and L N with H N layers. One unit of macroscopic height is N
lattice steps. The parameter C controls the size and slope of g. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism ThermodynamicLimit SurfaceBlocks OpenRouting
open PairGraph (bulkP)
noncomputable section

abbrev Space (L N : ℕ) := Rect N (L*N)
abbrev X (L N : ℕ) := east N (L*N)
abbrev Y (L N : ℕ) := north N (L*N)

def Test (L N : ℕ) (C : ℝ) (g : Space L N → ℝ) :=
  (∀ p, |g p| ≤ N*C) ∧ Grad (X L N) (Y L N) C g


end
end DiamondDimerizationEntropy.Mesh
