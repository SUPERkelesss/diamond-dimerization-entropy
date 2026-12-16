module

public import DiamondDimerizationEntropy.PlanePeriod
public import DiamondDimerizationEntropy.ScalarGridTangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace DiamondDimerizationEntropy.TriangleHeight
open Set MeasureTheory SlabIntegral Filter Topology LogGeometry AngularCorner PlaneClass PlaneGradient
noncomputable section

variable {U V : P → ℝ} {p q v : P} {b : ℝ}

/-- The slope constraint on the open upper half-plane. -/
def Feasible (U : P → ℝ) : Prop := ∀ᵐ p ∂μ, 0 < p.2 → slope U p ∈ triangle

/-- Support-function bound for all secants, including those on the boundary. -/
def Secant (U : P → ℝ) : Prop :=
  ∀ p q : P, 0 ≤ p.2 → 0 ≤ q.2 → U q - U p ≤ max (q.1-p.1) |q.2-p.2|

theorem of_cell (h : Period 1 b U)
    (a : ∀ᵐ p ∂μ.restrict (cell 1), slope U p ∈ triangle) : Feasible U := by
  have e := (ae_restrict_iff' (cell_measurable 1)).mp a
  have t : ∀ᵐ p ∂μ, ∀ k : ℤ, (p.1-(k:ℝ),p.2) ∈ cell 1 →
      slope U (p.1-k,p.2) ∈ triangle := by
    rw [ae_all_iff]
    exact fun k => ((measurePreserving_sub_right volume (k:ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))).quasiMeasurePreserving.ae e
  filter_upwards [t] with x hx hz
  have hp : Function.Periodic (fun y => slope U (y,x.2)) 1 := fun y => h.slope_add y _
  have z := hx ⌊x.1⌋ ⟨⟨sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one x.1]⟩,hz⟩
  have r := (hp.int_mul ⌊x.1⌋).sub_eq x.1
  simp only [mul_one] at r
  rwa [r] at z

theorem along {R : P → Prop} (a : ∀ᵐ p ∂μ, R p) (v : P) :
    ∀ᵐ p ∂μ, ∀ᵐ t : ℝ ∂volume, R (p + t • v) := by
  obtain ⟨S,s,m,h⟩ := exists_measurable_superset_of_null (ae_iff.mp a)
  have e : ∀ᵐ x ∂μ, x ∉ S := by rw [ae_iff]; simp only [not_not]; exact h
  have u : ∀ᵐ w ∂(volume : Measure ℝ).prod μ, w.2 + w.1 • v ∉ S := by
    apply (Measure.ae_prod_iff_ae_ae (m.compl.preimage
      (show Measurable (fun w : ℝ × P => w.2 + w.1 • v) by fun_prop))).mpr
    exact .of_forall fun t => (measurePreserving_add_right μ (t • v)).quasiMeasurePreserving.ae e
  have z := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae u)
  filter_upwards [z] with p hp
  filter_upwards [hp] with t ht
  exact by_contra fun hn => ht (s hn)

theorem line_deriv (d : DifferentiableAt ℝ U (p + b • v)) :
    deriv (fun t : ℝ => U (p + t • v)) b =
      v.1 * (slope U (p + b • v)).1 - v.2 * (slope U (p + b • v)).2 := by
  have a : HasDerivAt (fun t : ℝ => p + t • v) v b := by
    simpa using ((hasDerivAt_id' b).smul_const v).const_add p
  have e := d.hasFDerivAt.comp_hasDerivAt b a
  have eq : v = v.1 • ((1,0):P) + v.2 • ((0,1):P) := by ext <;> simp
  change deriv (U ∘ fun t : ℝ => p + t • v) b = _
  rw [e.deriv,← (ScalarGrid.slope_axes d).1,← (ScalarGrid.slope_axes d).2]
  conv_lhs => arg -1; rw [eq]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem support {u : P} (a : u ∈ triangle) (v : P) :
    v.1*u.1-v.2*u.2 ≤ max v.1 |v.2| := by
  have h : |u.2| ≤ 1-u.1 := abs_le.mpr ⟨by linarith [a.2.2],by linarith [a.2.1]⟩
  let m := max v.1 |v.2|
  have z : 0 ≤ m := (abs_nonneg _).trans (le_max_right _ _)
  have r : -(v.2*u.2) ≤ m*(1-u.1) :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul (le_max_right _ _) h (abs_nonneg _) z)
  have l : v.1*u.1 ≤ m*u.1 := mul_le_mul_of_nonneg_right (le_max_left _ _) a.1
  change _ ≤ m
  nlinarith only [r,l]

end
end DiamondDimerizationEntropy.TriangleHeight
