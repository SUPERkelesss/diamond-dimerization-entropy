module

public import DiamondDimerizationEntropy.DimerPlane

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

structure Trace (f : ℝ → ℝ) : Prop where
  period : ∀ x, f (x+1) = f x+1/4
  inc : ∀ x y, x ≤ y → 0 ≤ f y-f x ∧ f y-f x ≤ y-x

theorem Trace.bound (a : Trace f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x-x/4| ≤ C := by
  refine ⟨|f 0|+2,by positivity,?_⟩
  intro x
  have h : Function.Periodic (fun t => f t-t/4) 1 := by
    intro t
    simp only [a.period t]; ring
  have e : f (x-⌊x⌋*1)-(x-⌊x⌋*1)/4 = f x-x/4 := h.sub_int_mul_eq ⌊x⌋
  rw [← e,mul_one,abs_le]
  have z := a.inc 0 _ (sub_nonneg.mpr (Int.floor_le x))
  constructor <;> linarith only [z.1,z.2,Int.lt_floor_add_one x,Int.floor_le x,
    (abs_le.mp (le_refl |f 0|))]

/-- An explicit extension by a moving affine lower barrier. It is
exactly flat at equilibrium above a finite height. -/
def extension (f : ℝ → ℝ) (C : ℝ) (p : P) :=
  max (f p.1) (p.1/4-C+min p.2 (4*C)/2)

variable {C : ℝ}

theorem Trace.cone (a : Trace f) (C : ℝ) : Secant (extension f C) := by
  intro p q _ _
  rw [extension,extension,sub_le_iff_le_add,max_le_iff]
  have x := le_max_left (q.1-p.1) |q.2-p.2|
  have z := le_max_right (q.1-p.1) |q.2-p.2|
  have t := abs_nonneg (q.2-p.2)
  constructor
  · apply le_add_of_sub_left_le
    apply le_max_of_le_left
    rcases le_total p.1 q.1 with l|l
    · linarith only [(a.inc _ _ l).2,x]
    linarith only [(a.inc _ _ l).1,z,t]
  apply le_add_of_sub_left_le
  apply le_max_of_le_right
  have e : min q.2 (4*C) - min p.2 (4*C) ≤ |q.2-p.2| :=
    by
      rw [sub_le_iff_le_add,add_min]
      exact le_min (min_le_of_left_le (by linarith only [le_abs_self (q.2-p.2)]))
        (min_le_of_right_le (by linarith only [t]))
  linarith only [e,x,z,t]

theorem Trace.extend_period (a : Trace f) (C : ℝ) :
    Period 1 (1/4) (extension f C) := by
  intro x y
  simp only [extension,a.period x]
  rw [show (x+1)/4-C+min y (4*C)/2 = x/4-C+min y (4*C)/2+1/4 by ring,
    max_add_add_right]

theorem flat_tail (b : ∀ x : ℝ, |f x-x/4| ≤ C) (h : 4*C < p.2) :
    cost F (extension f C) p = 0 := by
  let L := fun p : P => p.1/4+C
  have eq : extension f C =ᶠ[𝓝 p] L := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with q hq
    rw [extension,min_eq_right (le_of_lt hq),
      max_eq_right (by linarith only [(abs_le.mp (b q.1)).2] :
        f q.1 ≤ q.1/4-C+4*C/2)]
    unfold L
    ring
  have g : slope L p = (1/4,0) := by
    exact Prod.ext (((hasDerivAt_id' p.1).div_const 4).add_const C).deriv
      (by simp [L,PlaneGradient.slope])
  rw [cost,Function.comp_apply,slope_eq_of_nhds eq,g,DimerCost.F_zero]

theorem Trace.extension_exists (a : Trace f) : ∃ U, Candidate f U := by
  obtain ⟨C,h,b⟩ := a.bound
  have bot (x z : ℝ) (hz : z ≤ 0) : extension f C (x,z) = f x := by
    simp only [extension]
    exact max_eq_left (by linarith only [(abs_le.mp (b x)).1,min_le_left z (4*C),hz])
  have l := flat_lip (a.cone C) bot
  refine ⟨_,l,a.cone C,a.extend_period C,fun x => bot x 0 le_rfl,?_⟩
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (4*C)
  have cs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable ((S.indicator (cost F (extension f C)))) μ :=
    (bounded_energy material l cs.measure_lt_top).integrable_indicator cs.measurableSet
  apply (hi.integrableOn (s := cell 1)).congr
  filter_upwards [ae_restrict_mem (cell_measurable 1)] with p hp
  rcases lt_or_ge (4*C) p.2 with z|z
  · rw [indicator_of_notMem (show p ∉ S from fun e => z.not_ge e.2.2),flat_tail b z]
  exact indicator_of_mem (show p ∈ S from
    ⟨Ico_subset_Icc_self hp.1,le_of_lt hp.2,z⟩) _

end
end DiamondDimerizationEntropy.DimerPlane
