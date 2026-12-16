module

public import DiamondDimerizationEntropy.FastProbeData
public import DiamondDimerizationEntropy.PlaneShift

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

open PlaneClass (shift slope_shift)

def fit (U W : P → ℝ) := shift 0 (W 0 - U 0) U

theorem fit_cost (L U W : P → ℝ) :
    PlaneClass.cost L (fit U W) = PlaneClass.cost L U := by
  funext p
  simp only [PlaneClass.cost,Function.comp_apply,fit,slope_shift,add_zero,Prod.mk.eta]

theorem fit_energy (L U W : P → ℝ) (S : Set P) :
    energy L S (fit U W) = energy L S U := by rw [PlaneClass.energy,fit_cost]; rfl

theorem Probes.attained (a : Probes i W (optimum f) N H β G D Z)
    (w : Candidate f W) (v : ∀ n, Lip 2 1 (V n))
    (p : ∀ n, Presents (N n) (H n*N n) (V n) (actual (Z n))) (u : Lip 2 1 U)
    (q : Period 1 (1/4) U) (l : TendstoLocallyUniformly V U atTop) :
    Cheapest f (fit U W) ∧ energy observedQ (box (1/(i:ℝ))) (fit U W) ≤ 0 := by
  let : NeZero i := ⟨a.odd.pos.ne'⟩
  have t := a.data w v p
  obtain ⟨g,b⟩ := t.lower u l
  have e := a.matching w v p u l
  have c := (TriangleHeight.of_cell q (t.triangle_ae u l)).secant (u.loc material.x.le material.z.le)
  have r : Candidate f (fit U W) := by
    refine ⟨u.shift _ _,?_,q.shift _ _,?_,?_⟩
    · intro x y hx hy
      simp only [fit,shift,add_zero,Prod.mk.eta,add_sub_add_right_eq_sub]
      exact c x y hx hy
    · intro x
      simp only [fit,shift,add_zero]
      linarith only [e.all q w.period x,w.trace x]
    rw [PlaneClass.FiniteCost,fit_cost]
    exact g
  have m := r.lower
  rw [fit_energy] at m
  refine ⟨⟨r,fun Y y => ?_⟩,?_⟩
  · rw [fit_energy]
    exact b.trans y.lower
  rw [fit_energy]
  exact t.nonpositive u l m

/-- Under equality of bulk entropies, every attainable trace has
a cheapest extension with nonpositive response at the chosen depth. -/
theorem attain (he : sIh ≤ sIc) (w : Candidate f W) (o : Odd i) :
    ∃ U, Cheapest f U ∧ energy observedQ (box (1/(i:ℝ))) U ≤ 0 := by
  obtain ⟨N,H,nz,β,G,D,Z,a⟩ := probes he w o
  choose V v q z p using fun n => (valid (a.witness n).field).represent
    material.x.le material.z.le
  have bg := a.family.background.const_add (1/4:ℝ)
  rw [add_zero] at bg
  obtain ⟨j,hj,U,u,t,_,l⟩ := ScalarGrid.compact material.x.le material.z.le v q z bg
  let : ∀ n, NeZero ((N ∘ j) n) := fun n => nz (j n)
  exact ⟨_,(a.sub hj).attained (V := V ∘ j) w (fun n => v _) (fun n => p _) u t l⟩

end
end DiamondDimerizationEntropy.Fast
