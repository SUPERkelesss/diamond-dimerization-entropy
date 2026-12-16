module

public import DiamondDimerizationEntropy.TriangleCone
public import DiamondDimerizationEntropy.FastTriangle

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

open TriangleHeight
open PlaneGradient (slope grad_slope)

structure Candidate (f : ℝ → ℝ) (U : P → ℝ) : Prop where
  lip : Lip 2 1 U
  cone : Secant U
  period : Period 1 (1/4) U
  trace : PlaneClass.Fixed f U
  finite : FiniteCost F (cell 1) U

structure Cheapest (f : ℝ → ℝ) (U : P → ℝ) : Prop extends Candidate f U where
  optimal : ∀ V, Candidate f V → energy F (cell 1) U ≤ energy F (cell 1) V

variable {f : ℝ → ℝ} {r : ℝ} {U : P → ℝ}

theorem Candidate.loc (a : Candidate f U) : LocallyLipschitz U :=
  a.lip.loc material.x.le material.z.le

/-- A small contraction toward the constant equilibrium slope
gives the slack needed to round the height on a square mesh. -/
def mix (r : ℝ) (U : P → ℝ) (p : P) := (1-r)*U p + r/4*p.1

theorem mix_period (a : Period 1 (1/4) U) (r : ℝ) : Period 1 (1/4) (mix r U) := by
  intro x z
  simp only [mix,a x z]
  ring

theorem mix_lip (a : Lip 2 1 U) (hr : r ∈ Set.Icc (0:ℝ) 1) : Lip 2 1 (mix r U) := by
  have s := sub_nonneg.mpr hr.2
  constructor
  · intro x y z
    rw [mix,mix,add_sub_add_comm,← mul_sub,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg s,abs_of_nonneg (div_nonneg hr.1 (by norm_num))]
    apply (add_le_add (mul_le_mul_of_nonneg_left (a.x x y z) s) le_rfl).trans
    nlinarith only [mul_nonneg hr.1 (abs_nonneg (x-y))]
  intro x z t
  simp only [mix,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg s]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr.1)).trans (a.z _ _ _)

theorem mix_cost (a : Candidate f U) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    FiniteCost F (cell 1) (mix r U) ∧ energy F (cell 1) (mix r U) ≤ energy F (cell 1) U := by
  have le : PlaneClass.cost F (mix r U) ≤ᵐ[μ.restrict (cell 1)] PlaneClass.cost F U := by
    filter_upwards [ae_restrict_mem (PlaneClass.cell_measurable _),
      ae_restrict_of_ae (grad_slope a.loc),
      ae_restrict_of_ae (a.cone.feasible a.loc)] with p hp d g
    have e : slope (mix r U) p = (1-r) • slope U p + r • ((1/4,0) : P) := by
      have x := (d.1.const_mul (1-r)).add ((hasDerivAt_id' p.1).const_mul (r/4))
      have z := (d.2.const_mul (1-r)).add_const (r/4*p.1)
      apply Prod.ext
      · change deriv (fun t => (1-r)*U (t,p.2) + r/4*t) p.1 = (1-r)*(slope U p).1 + r*(1/4)
        exact x.deriv.trans (by ring)
      change -deriv (fun t => (1-r)*U (p.1,t) + r/4*p.1) p.2 = (1-r)*(slope U p).2 + r*0
      rw [z.deriv]; ring
    have k := DimerCost.F_convex.2 (g hp.2) DimerCost.center_mem
      (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    change F (slope (mix r U) p) ≤ F (slope U p)
    rw [e]
    simp only [smul_eq_mul,DimerCost.F_zero,mul_zero,add_zero] at k
    exact k.trans (mul_le_of_le_one_left (DimerCost.density.nn _ (g hp.2)) (sub_le_self _ hr.1))
  have m := mix_lip a.lip hr
  have x : FiniteCost F (cell 1) (mix r U) := by
    exact a.finite.mono_nonneg (PlaneClass.measurable_cost material m).aestronglyMeasurable
      (.of_forall (PlaneClass.nonnegative material m)) le
  exact ⟨x,integral_mono_ae x a.finite le⟩

end
end DiamondDimerizationEntropy.Fast
