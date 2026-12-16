module

public import DiamondDimerizationEntropy.FastRecovery

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

open ThermodynamicLimit
variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G D : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))}
  {U W : P → ℝ} {i : ℕ} {C ε : ℝ} {f : ℝ → ℝ}

def costs (f : ℝ → ℝ) : Set ℝ :=
  {z | ∃ U, Candidate f U ∧ energy F (cell 1) U = z}

def optimum (f : ℝ → ℝ) := sInf (costs f)

theorem costs_bdd (f : ℝ → ℝ) : BddBelow (costs f) := by
  refine ⟨0,?_⟩
  rintro z ⟨U,a,rfl⟩
  exact PlaneClass.nonnegative_energy material _ a.lip

theorem Candidate.lower (a : Candidate f U) : optimum f ≤ energy F (cell 1) U :=
  csInf_le (costs_bdd f) ⟨U,a,rfl⟩

theorem Candidate.approach (a : Candidate f U) (he : 0 < ε) :
    ∃ W, Candidate f W ∧ energy F (cell 1) W < optimum f + ε := by
  have h : (costs f).Nonempty := ⟨_,U,a,rfl⟩
  obtain ⟨z,⟨W,w,rfl⟩,p⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (optimum f) he)
  exact ⟨W,w,p⟩

end
end DiamondDimerizationEntropy.Fast
