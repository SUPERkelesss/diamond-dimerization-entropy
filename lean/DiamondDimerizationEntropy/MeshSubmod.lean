module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSubmod.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshPrice

/-! Stability of Test under pairwise minimum and maximum. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {L H d N : ℕ} {C η : ℝ} {f g : Space L N → ℝ}

theorem inf_contract {a b c d w : ℝ} (h : |a-b| ≤ w) (e : |c-d| ≤ w) :
    |min a c - min b d| ≤ w := by
  rw [abs_le] at h e ⊢
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem sup_contract {a b c d w : ℝ} (h : |a-b| ≤ w) (e : |c-d| ≤ w) :
    |max a c - max b d| ≤ w := by
  rw [abs_le] at h e ⊢
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem Test.inf (a : Test L N C f) (b : Test L N C g) : Test L N C (f ⊓ g) := by
  refine ⟨fun p => ?_, fun p v hv => inf_contract (a.2 p v hv) (b.2 p v hv)⟩
  rw [Pi.inf_apply,min_def]
  split <;> first | exact a.1 p | exact b.1 p

theorem Test.sup (a : Test L N C f) (b : Test L N C g) : Test L N C (f ⊔ g) := by
  refine ⟨fun p => ?_, fun p v hv => sup_contract (a.2 p v hv) (b.2 p v hv)⟩
  rw [Pi.sup_apply,max_def]
  split <;> first | exact a.1 p | exact b.1 p


end
end DiamondDimerizationEntropy.Mesh
