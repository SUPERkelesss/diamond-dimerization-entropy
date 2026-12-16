module

public import DiamondDimerizationEntropy.FastWitness
public import DiamondDimerizationEntropy.ScalarGridAlgebra
public import DiamondDimerizationEntropy.DimerLift
import all DiamondDimerizationEntropy.DimerOptimizer

/-! The actual vertical occupation is the horizontal slope of the
height. In particular, the limiting increment is 1/4, distinct from
the centered mesh variable. The observation is the uncentered shear q. -/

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

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {U : P → ℝ} {b j y : ℝ}

def projection (a : Tilt) : P := (a 3,a 1-a 2)
def direction (a : Tilt) := 1/4 - a 0
def observedQ := StripFlux.flow DimerCost.A

theorem observed_cont : Continuous observedQ :=
  continuous_const.sub DimerCost.A_continuous

theorem F_nonneg (u : P) : 0 ≤ F u := by
  have t := DimerCost.projectSlope_mem u
  exact (charge_bounds (DimerCost.row_mem.mpr ⟨t,(DimerCost.picked t 0).1⟩)).1

theorem material : Material 2 1 F :=
  ⟨by norm_num,one_pos,F_continuous,fun u _ => F_nonneg u⟩

theorem project_marks (b j y : ℝ) : projection (marks true b j y) = (1/4+b,j) := by
  ext <;> simp [projection,marks]; ring

theorem direct_marks (b j y : ℝ) : direction (marks true b j y) = y := by
  simp [direction,marks]

theorem on_fibre {a : Tilt} (h : a ∈ domain) :
    DimerCost.row (projection a) (a 0) = a := by
  have e := h.2
  rw [Fin.sum_univ_four] at e
  funext i
  fin_cases i <;> simp [DimerCost.row,projection] <;> linarith only [e]

theorem projected {a : Tilt} (h : a ∈ domain) :
    projection a ∈ triangle ∧ a 0 ∈ DimerCost.fibre (projection a) :=
  DimerCost.row_mem.mp (by rw [on_fibre h]; exact h)

theorem charge_least {a : Tilt} (h : a ∈ domain) :
    F (projection a) ≤ charge a :=
  (DimerCost.F_min (projected h).1 (projected h).2).trans_eq (congrArg charge (on_fibre h))

theorem at_least {a : Tilt} (h : a ∈ domain) (e : charge a ≤ F (projection a)) :
    observedQ (projection a) = direction a := by
  have y := DimerCost.F_unique (projected h).1 (projected h).2 (by rwa [on_fibre h])
  rw [observedQ,StripFlux.flow,direction,y]

theorem lift_optimal (p : (b,j) ∈ triangle) :
    ∃ y : ℝ, marks true (b-1/4) j y ∈ domain ∧ cost true (b-1/4) j y = F (b,j) := by
  refine ⟨1/4 - DimerCost.A (b,j),?_,?_⟩
  · simpa only [DimerCost.row_marks] using DimerCost.A_row p
  simp only [DimerCost.F_eq p,DimerCost.row_marks,cost]

/-- Restoring the constant offset preserves the divergence equation. -/
def actual {X : Type} (V : Flow X) : Flow X where
  b k x := 1/4 + V.b k x
  j := V.j
  q := V.q

theorem valid (v : Scalar up t B V) : Valid 2 1 (1/4+B) t (actual V) := by
  refine ⟨?_,?_,fun _ l x => (v.free.ok.bounds l x).2.1,?_⟩
  · simp only [actual,expect_add_distrib,Fintype.expect_const,v.mean]
  · intro k hk x
    exact (abs_add_le _ _).trans ((add_le_add le_rfl (v.free.bound hk x)).trans (by norm_num))
  intro k hk x
  simp only [actual,v.free.div k hk]
  ring

end
end DiamondDimerizationEntropy.Fast
