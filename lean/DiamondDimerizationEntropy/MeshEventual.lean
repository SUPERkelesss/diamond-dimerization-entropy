module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshEventual.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSquare

/-! Finite-height comparison with arbitrarily small error in the
macroscopic normalization. Tile size is chosen first, then horizontal
and vertical resolution. The bounds are simultaneous in the tests. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Filter Topology Prism ThermodynamicLimit OpenRouting
open PairGraph (bulkP)
noncomputable section

theorem small_factor (D : ℝ) {η : ℝ} (h : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r*D ≤ η := by
  let r := min 1 (η/(|D|+1))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,min_le_left _ _,?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self D).trans (by linarith)) hr.le).trans
    ((le_div_iff₀ (by positivity : 0 < |D|+1)).mp (min_le_right _ _))


end
end DiamondDimerizationEntropy.Mesh
