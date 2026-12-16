module

public import DiamondDimerizationEntropy.DimerCentral

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

/-- A compact replacement is tested on the centered period and the
unaffected part of that period is then subtracted. -/
theorem Solved.replace (s : Solved f U) {S : Set P} (h : IsCompact S)
    (sub : ∀ p ∈ S, |p.1| < 1/2 ∧ 0 ≤ p.2)
    (v : LocallyLipschitz V) (c : Feasible V) (off : ∀ p ∉ S, V p = U p)
    (b : ∀ x z : ℝ, z ≤ 0 → V (x,z) = f x) :
    FiniteCost F S V ∧ energy F S U ≤ energy F S V := by
  have ss : S ⊆ central := by
    intro p hp
    have t := abs_le.mp (sub p hp).1.le
    exact ⟨⟨by linarith only [t.1],t.2⟩,(sub p hp).2⟩
  have y (z : ℝ) : V (1/2,z) = V (-1/2,z)+1/4 := by
    have l : ((1/2,z) : P) ∉ S := fun t => by
      have a : |(1:ℝ)/2| < 1/2 := (sub _ t).1
      norm_num at a
    have r : ((-1/2,z) : P) ∉ S := fun t => by
      have a : |-(1:ℝ)/2| < 1/2 := (sub _ t).1
      norm_num at a
    rw [off _ l,off _ r,← s.period (-1/2) z,show (-1/2:ℝ)+1 = 1/2 by norm_num]
  have q := c.secant v
  have l := flat_lip q b
  have i := (central_energy s.lip s.period).1.mpr s.finite
  have e : cost F U =ᵐ[μ.restrict (central \ S)] cost F V := by
    filter_upwards [ae_restrict_mem (central_meas.diff h.measurableSet),
      ae_restrict_of_ae (contact s.loc v)] with p hp he
    exact congrArg F (he (off p hp.2).symm)
  have a := bounded_energy material l h.measure_lt_top
  have iv : FiniteCost F central V := by
    have d : IntegrableOn (cost F V) (central \ S) μ :=
      Integrable.congr (IntegrableOn.mono_set i sdiff_subset) e
    exact (IntegrableOn.union a d).mono_set fun p hp =>
      (em (p ∈ S)).imp_right fun j => ⟨hp,j⟩
  have j := s.central_test l q y (fun x => b x 0 le_rfl) iv
  have eq := integral_congr_ae e
  rw [setIntegral_sdiff h.measurableSet i ss,setIntegral_sdiff h.measurableSet iv ss] at eq
  refine ⟨a,?_⟩
  unfold energy at j ⊢
  linarith only [eq,j]

open LogCoordinates

theorem Solved.range (s : Solved f U) : PhysicalPatch.Range U := by
  apply (ae_restrict_iff' open_upper.measurableSet).mpr
  exact s.cone.feasible s.loc

theorem Solved.near (s : Solved f U) : PhysicalPatch.Near F U := by
  refine ⟨1/2,by norm_num,?_⟩
  intro S h top small V v off ran
  have sub (p : P) (hp : p ∈ S) : |p.1| < 1/2 ∧ 0 ≤ p.2 := by
    have d := small hp
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,
      sub_zero,max_lt_iff] at d
    exact ⟨d.1,le_of_lt (top hp)⟩
  have b (x z : ℝ) (hz : z ≤ 0) : V (x,z) = f x :=
    (off _ (fun k => hz.not_gt (top k))).trans (s.bottom x z hz)
  obtain ⟨iv,le⟩ := s.replace h sub v ((ae_restrict_iff' open_upper.measurableSet).mp ran) off b
  let G := fun p => F (slope V p)-F (slope U p)
  have same (p : P) (hp : p ∉ S) : G p = 0 := by
    have j : V =ᶠ[𝓝 p] U := by
      filter_upwards [h.isClosed.isOpen_compl.mem_nhds hp] with q hq
      exact off _ hq
    exact sub_eq_zero.mpr (congrArg F (slope_eq_of_nhds j))
  change 0 ≤ ∫ p in LogCoordinates.upper, G p ∂μ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ.restrict LogCoordinates.upper) same,
    Measure.restrict_restrict_of_subset top]
  change 0 ≤ ∫ p in S, cost F V p-cost F U p ∂μ
  rw [integral_sub iv (bounded_energy material s.lip h.measure_lt_top)]
  exact sub_nonneg.mpr le

end
end DiamondDimerizationEntropy.DimerPlane
