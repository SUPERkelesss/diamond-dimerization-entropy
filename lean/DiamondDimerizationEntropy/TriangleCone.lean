module

public import DiamondDimerizationEntropy.TriangleSecant
public import DiamondDimerizationEntropy.Characteristics

@[expose] public section
namespace DiamondDimerizationEntropy.TriangleHeight
open Set MeasureTheory SlabIntegral Filter Topology LogGeometry AngularCorner PlaneClass PlaneGradient
noncomputable section

variable {U V : P → ℝ} {p q v : P} {b : ℝ}

theorem Secant.direction (h : Secant U) (d : DifferentiableAt ℝ U p)
    (hp : 0 < p.2) (v : P) :
    v.1*(slope U p).1 - v.2*(slope U p).2 ≤ max v.1 |v.2| := by
  have d' : DifferentiableAt ℝ U (p + (0:ℝ) • v) := by simpa
  have a : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  let f := fun t : ℝ => U (p+t • v)
  have e : HasDerivAt f (deriv f 0) 0 :=
    (d'.hasFDerivAt.comp_hasDerivAt 0 a).differentiableAt.hasDerivAt
  have r : deriv f 0 = v.1*(slope U p).1 - v.2*(slope U p).2 := by
    simpa only [zero_smul,add_zero] using line_deriv d'
  rw [← r]
  have lt := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (e.hasDerivWithinAt (s := Ioi 0))
  have z : 0 < (p + (0:ℝ) • v).2 := by simpa
  have w : Continuous (fun t : ℝ => (p + t • v).2) := by fun_prop
  apply le_of_tendsto lt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (w.continuousAt.eventually (lt_mem_nhds z))] with t ht hq
  change 0 < t at ht
  have l := h p (p+t • v) hp.le (le_of_lt hq)
  change _ ≤ max (p.1+t*v.1-p.1) |p.2+t*v.2-p.2| at l
  rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_of_pos ht,
      ← mul_max_of_nonneg _ _ ht.le] at l
  rw [slope_def_field,sub_zero,div_le_iff₀ ht,mul_comm]
  simpa only [f,zero_smul,add_zero] using l

theorem Secant.feasible (h : Secant U) (u : LocallyLipschitz U) : Feasible U := by
  filter_upwards [LogMin.ae_diff u] with x d hx
  have a := h.direction d hx (-1,0)
  have b := h.direction d hx (1,-1)
  have c := h.direction d hx (1,1)
  norm_num at a b c
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Secant.horizontal (h : Secant U) :
    LimitSlopes.Horizontal (fun x z => U (x,z)) := by
  intro z hz x y hxy
  have a := h (x,z) (y,z) hz hz
  have b := h (y,z) (x,z) hz hz
  simp only [sub_self,abs_zero,max_eq_left (sub_nonneg.mpr hxy),
    max_eq_right (sub_nonpos.mpr hxy)] at a b
  exact ⟨by linarith,a⟩

theorem Secant.vertical (h : Secant U) :
    LimitSlopes.Vertical (fun x z => U (x,z)) := by
  intro x z t hz ht
  have a := h (x,t) (x,z) ht hz
  have b := h (x,z) (x,t) hz ht
  simp only [sub_self,max_eq_right (abs_nonneg (z-t)),max_eq_right (abs_nonneg (t-z))] at a b
  rw [abs_sub_comm t z] at b
  exact abs_le.mpr ⟨by linarith,a⟩

theorem Secant.cone (h : Secant U) :
    Characteristics.Cone (fun x z => U (x,z)) := by
  intro x y z t hz ht e
  exact (h (x,z) (y,t) hz ht).trans (max_le le_rfl e)

theorem Secant.row (h : Secant U) (x y z : ℝ) (hz : 0 ≤ z) :
    |U (x,z) - U (y,z)| ≤ |x-y| := by
  rcases le_total x y with l|l
  · rw [abs_sub_comm,abs_of_nonneg (h.horizontal z hz x y l).1,abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr l)]
    exact (h.horizontal z hz x y l).2
  rw [abs_of_nonneg (h.horizontal z hz y x l).1,abs_of_nonneg (sub_nonneg.mpr l)]
  exact (h.horizontal z hz y x l).2

end
end DiamondDimerizationEntropy.TriangleHeight
