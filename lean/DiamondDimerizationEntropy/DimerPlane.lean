module

public import DiamondDimerizationEntropy.FastAttain
public import DiamondDimerizationEntropy.PlaneFlatten
public import DiamondDimerizationEntropy.CornerTest

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

/-- Choose the extension below the bottom once and for all. -/
structure Solved (f : ℝ → ℝ) (U : P → ℝ) : Prop extends Cheapest f U where
  bottom : ∀ x z : ℝ, z ≤ 0 → U (x,z) = f x

theorem flat_lip (c : Secant U) (e : ∀ x z : ℝ, z ≤ 0 → U (x,z) = f x) :
    Lip 2 1 U := by
  have h (x z : ℝ) : U (x,z) = U (x,max z 0) := by
    rcases le_total z 0 with a|a
    · rw [max_eq_right a,e x z a,e x 0 le_rfl]
    rw [max_eq_left a]
  constructor
  · intro x y z
    rw [h x z,h y z]
    exact (c.row x y _ (le_max_right _ _)).trans (by linarith [abs_nonneg (x-y)])
  intro x z t
  rw [h x z,h x t,one_mul]
  exact (c.vertical x _ _ (le_max_right _ _) (le_max_right _ _)).trans
    (abs_max_sub_max_le_abs z t 0)

theorem flat_energy (L U : P → ℝ) (S : Set P)
    (z : ∀ᵐ p ∂μ.restrict S, 0 < p.2) : energy L S (flatten U) = energy L S U :=
  integral_congr_ae (z.mono fun _ h => cost_flatten L U h)

theorem solved (a : Cheapest f U) : Solved f (flatten U) := by
  have z : ∀ᵐ x ∂μ.restrict (cell 1), 0 < x.2 :=
    (ae_restrict_mem (cell_measurable _)).mono fun _ h => h.2
  have q : PlaneClass.cost F (flatten U) =ᵐ[μ.restrict (cell 1)] PlaneClass.cost F U :=
    z.mono fun _ h => cost_flatten F U h
  have b (x y : ℝ) (hy : y ≤ 0) : flatten U (x,y) = f x := by
    simp only [flatten,max_eq_right hy,a.trace x]
  refine ⟨⟨⟨a.lip.flatten zero_le_one,?_,fun x z => a.period x (max z 0),
    fun x => b x 0 le_rfl,Integrable.congr a.finite q.symm⟩,?_⟩,b⟩
  · intro p r hp hr
    simpa only [flatten,max_eq_left hp,max_eq_left hr,Prod.mk.eta] using a.cone p r hp hr
  intro W w
  rw [flat_energy _ _ _ z]
  exact a.optimal W w

theorem flat_probe (i : ℕ) (U : P → ℝ) :
    energy observedQ (ScalarGrid.box (1/(i:ℝ))) (flatten U) =
      energy observedQ (ScalarGrid.box (1/(i:ℝ))) U := by
  apply flat_energy
  filter_upwards [ae_restrict_mem (ScalarGrid.box_meas _),
    ae_restrict_of_ae (Cylinder.avoid_level 0)] with p h l
  exact lt_of_le_of_ne h.2.1 l.symm

theorem obtain_solution (he : ThermodynamicLimit.sIh ≤ ThermodynamicLimit.sIc)
    (a : Candidate f V) {i : ℕ} (o : Odd i) :
    ∃ U, Solved f U ∧ energy observedQ (ScalarGrid.box (1/(i:ℝ))) U ≤ 0 := by
  obtain ⟨U,u,p⟩ := Fast.attain he a o
  exact ⟨_,solved u,(flat_probe i U).le.trans p⟩

end
end DiamondDimerizationEntropy.DimerPlane
