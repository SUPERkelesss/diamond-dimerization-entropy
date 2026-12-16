module

public import DiamondDimerizationEntropy.DimerPlane
import all DiamondDimerizationEntropy.DimerOptimizer

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

/-- We use an everywhere defined triangular field, agreeing with the
ordinary derivatives almost everywhere on the upper half-plane. -/
def field (U : P → ℝ) : P → P := DimerCost.projectSlope ∘ slope U

theorem Solved.gradient (s : Solved f U) :
    ∀ᵐ p ∂μ, 0 < p.2 → slope U p = field U p :=
  (s.cone.feasible s.loc).mono fun _p hp h => (DimerCost.projectSlope_eq (hp h)).symm

theorem Solved.flux (s : Solved f U) : StripFlux.Field U (field U) := by
  have c : Continuous DimerCost.projectSlope := by unfold DimerCost.projectSlope; fun_prop
  refine ⟨s.loc,?_,c.measurable.comp (measurable_slope s.loc),
    fun p => DimerCost.projectSlope_mem _,?_⟩
  · intro x z hz
    simpa only [sub_zero,abs_of_nonneg hz] using s.cone.vertical x z 0 hz le_rfl
  filter_upwards [s.gradient,grad_slope s.loc] with p hp hd z
  rw [hp z] at hd
  exact hd

theorem Solved.admissible (s : Solved f U) :
    Patch.Admissible Cylinder.strip U (field U) := by
  refine ⟨s.loc,s.flux.meas,s.flux.mem,?_⟩
  filter_upwards [ae_restrict_of_ae s.flux.grad,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with p h v
  exact h v.2

theorem slope_admissible {S : Set P} {Z : P → P} (a : Patch.Admissible S U Z) :
    slope U =ᵐ[μ.restrict S] Z := by
  filter_upwards [a.grad] with p hp
  exact Prod.ext hp.1.deriv (by rw [PlaneGradient.slope]; dsimp; rw [hp.2.deriv,neg_neg])

theorem strip_measure : μ.restrict Cylinder.strip = μ.restrict (cell 1) := by
  unfold Cylinder.strip cell μ
  rw [← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := 1))]

theorem strip_cost {Z : P → P} (a : Patch.Admissible Cylinder.strip U Z) :
    (Patch.FiniteCost F Z ↔ FiniteCost F (cell 1) U) ∧
    Patch.value Cylinder.strip F Z = energy F (cell 1) U := by
  have e : (fun p => F (Z p)) =ᵐ[μ.restrict Cylinder.strip] cost F U :=
    (slope_admissible a).mono fun _ h => congrArg F h.symm
  unfold Patch.FiniteCost Patch.value FiniteCost energy IntegrableOn
  rw [← strip_measure]
  exact ⟨integrable_congr e,integral_congr_ae e⟩

theorem Solved.minimizer (s : Solved f U) :
    Patch.Minimizer F U (field U) (1/4) := by
  have h := strip_cost s.admissible
  refine ⟨s.admissible,fun p => s.period p.1 p.2,h.1.mpr s.finite,?_⟩
  intro V Z a p i e
  have q : Period 1 (1/4) V := fun x z => p (x,z)
  have b (x z : ℝ) (hz : z ≤ 0) : V (x,z) = f x := (e (x,z) hz).trans (s.bottom x z hz)
  have r : ∀ᵐ p ∂μ.restrict (cell 1), slope V p ∈ triangle := by
    rw [← strip_measure]
    exact (slope_admissible a).mono fun p hp => hp.symm ▸ a.mem p
  have u := (of_cell q r).secant a.lip
  rw [h.2,(strip_cost a).2]
  exact s.optimal _ ⟨flat_lip u b,u,q,fun x => b x 0 le_rfl,(strip_cost a).1.mp i⟩

theorem Solved.order (s : Solved f U) (v : Solved g V) (h : f ≤ g) (x z : ℝ) :
    U (x,z) ≤ V (x,z) := by
  have b (p : P) (hp : p.2 ≤ 0) : U p ≤ V p := by
    change U (p.1,p.2) ≤ V (p.1,p.2)
    rw [s.bottom _ _ hp,v.bottom _ _ hp]
    exact h _
  rcases le_total z 0 with hz|hz
  · exact b _ hz
  have t : Function.Periodic (fun y => U (y,z)-V (y,z)) 1 := fun y => by
    simp only [s.period y z,v.period y z,add_sub_add_right_eq_sub]
  have r := Patch.order DimerCost.density s.minimizer v.minimizer b
    (x := x-⌊x⌋*1) (by constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]) hz
  have eq : U (x-⌊x⌋*1,z)-V (x-⌊x⌋*1,z) = U (x,z)-V (x,z) :=
    t.sub_int_mul_eq ⌊x⌋
  exact sub_nonpos.mp (eq.symm.trans_le (sub_nonpos.mpr r))

theorem Solved.unique (s : Solved f U) (v : Solved f V) : U = V := by
  funext ⟨x,z⟩
  exact (s.order v le_rfl x z).antisymm (v.order s le_rfl x z)

end
end DiamondDimerizationEntropy.DimerPlane
