module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastImprove.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastSeal
public import DiamondDimerizationEntropy.FastStrict

/-! The free scalar value can be tested by a strictly interior scalar trial that returns to its own mean. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem improve (a : Interior B g h) (k : Tame q D)
    (cap : CanSeal N H g D ε) (hr : 0 ≤ r) (l : r ≤ h)
    (small : D*(2*(r/h)) ≤ ε) (v : Scalar up (H*N) B V) :
    ∃ W, Trial up (H*N) B r W ∧ score q W up (H*N) B g ≤ score q V up (H*N) B g + 2*ε := by
  rcases le_total D (score q V up (H*N) B g) with d|d
  · have t := flat_trial (a.margin.trans (sub_le_sub_left l _)) hr (l.trans a.small) a.rho N up (H*N)
    have nn := mul_nonneg k.nn (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (div_nonneg hr a.pos.le))
    refine ⟨_,t,?_⟩
    rw [score_flat]
    linarith only [(k.cost (fun _ => B) (fun _ => a.bound.trans (by norm_num))).2,d,nn,small]
  have e : excess V up (H*N) B g ≤ D := by
    unfold score at d
    linarith only [d,(k.cost _ v.free.base).1]
  obtain ⟨P,u,o,y⟩ := cap a k v e
  obtain ⟨W,p,t⟩ := improve_margin u o a k hr l
  refine ⟨W,p,?_⟩
  linarith only [t,y,small]

end
end DiamondDimerizationEntropy.Fast
