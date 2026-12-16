module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalComparison.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalChoice

/-! Two-scale comparison on a good region. The depth and the force are fixed before the localization precision. The target field works against all strict trials simultaneously. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {A N H T : ℕ} [NeZero A] [NeZero N] {σ : ℕ → Bool}
  {U : Flow (Space (A^11) N)} {V : Flow (ZMod N)}
  {w : ZMod (A^11*N) → ℝ} {r c g K B : ℝ} {δ : ℝ}
variable {α D : ℝ} {q : Penalty (ZMod N)}
variable {τ : ℕ → Bool} {d : ℕ} {C η ζ ε ι : ℝ}

theorem Compares.mono {t : ℕ} (a : Compares q σ τ t B g r ε) (h : ε ≤ η) :
    Compares q σ τ t B g r η := by
  obtain ⟨Z,z,v⟩ := a
  exact ⟨Z,z,fun V k => (v V k).trans (add_le_add_right h _)⟩

theorem Plan.localize (plan : Plan H g D ε r K δ α ι)
    (a : Room A H N r K c g ι w) {hz : 0 ≤ ζ}
    (ref : reference (A^11) N (A^9) T d σ c g ζ hz U)
    (rule : SamePrice N (X (A^11) N) (Y (A^11) N) (stretch d τ) (stretch d σ) T C η)
    (budget : capacity A c g α D ≤ C) (h : H*N ≤ T)
    (hb : Interior B g r) (good : deviation w (coarse (U.b 0)) B ≤ area w*ι)
    (z : Tiled N w) (k : Tame q D)
    (err : ζ+2*η ≤ area w*(ε/4)) :
    Compares q (stretch d σ) (stretch d τ) (H*N) B g r ε := by
  have e := err.trans (mul_le_mul_of_nonneg_left
    (show ε/4 ≤ ε/2 - chargeIn H g r K ι α D by linarith only [plan.inFee]) a.region.pos.le)
  have f : 5*ι ≤ r^2 := by linarith only [plan.finer,plan.fix]
  obtain ⟨W,u,b⟩ := a.transfer ref rule budget h hb good z plan.strong.le k f e
  have m := a.mono plan.finer plan.tiny
  exact (m.compares b u hb k h plan.fix plan.strong plan.force).mono (by linarith only [plan.outFee])

end
end DiamondDimerizationEntropy.Localize
