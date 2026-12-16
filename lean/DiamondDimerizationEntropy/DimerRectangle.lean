module

public import DiamondDimerizationEntropy.DimerLocal

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

theorem paste {S : Set P} (c : IsCompact S) (u : Lip 2 1 U)
    (v : LocallyLipschitz V) (e : EqOn U V (frontier S)) :
    ∃ W : P → ℝ, LocallyLipschitz W ∧ EqOn W V S ∧ (∀ p ∉ S, W p = U p) := by
  obtain ⟨K,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact c v.locallyLipschitzOn
  obtain ⟨L,l,r⟩ := h.extend_real
  let A : ℝ := K+2
  have a : 2 ≤ A := le_add_of_nonneg_left (by positivity)
  have b : (K:ℝ) ≤ A := le_add_of_nonneg_right (by norm_num)
  have g : Lip A A U :=
    ⟨fun x y z => (u.x x y z).trans (mul_le_mul_of_nonneg_right a (abs_nonneg _)),
      fun x y z => (u.z x y z).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
  have j : Lip A A L := by
    have d (x y : P) := (l.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right b dist_nonneg)
    constructor
    · intro x y z
      simpa only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (x-y)),
        Real.dist_eq] using d (x,z) (y,z)
    intro x y z
    simpa only [Prod.dist_eq,dist_self,max_eq_right (abs_nonneg (y-z)),
      Real.dist_eq] using d (x,y) (x,z)
  have m : EqOn U L (frontier S) :=
    fun _ p => (e p).trans (r (c.isClosed.frontier_subset p))
  exact ⟨glue S U L,(g.glue j m).loc (by linarith) (by linarith),
    fun _ p => (glue_of_mem p).trans (r p).symm,fun _ hp => glue_of_notMem hp⟩

open StripFlux (rect)

theorem frontier_edge (h : p ∈ frontier (rect a b t)) : Patch.edge a b t p := by
  have l : p ∈ rect a b t := (isClosed_Icc.prod isClosed_Icc).frontier_subset h
  refine ⟨l,?_⟩
  by_contra! z
  apply h.2
  apply mem_interior_iff_mem_nhds.mpr
  exact prod_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne l.1.1 z.1.symm)
    (lt_of_le_of_ne l.1.2 z.2.1)) (Icc_mem_nhds (lt_of_le_of_ne l.2.1 z.2.2.1.symm)
    (lt_of_le_of_ne l.2.2 z.2.2.2))

theorem Solved.rectangle (s : Solved f U) (l : -(1:ℝ)/2 < a) (r : b < 1/2) (t : ℝ) :
    Patch.Minimum a b t U (field U) F := by
  intro J Z h e
  let S := rect a b t
  have c : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨W,w,y,off⟩ := paste c s.lip h.lip (fun _ hp => (e _ (frontier_edge hp)).symm)
  have sub (p : P) (hp : p ∈ S) : |p.1| < 1/2 ∧ 0 ≤ p.2 :=
    ⟨abs_lt.mpr ⟨by linarith only [hp.1.1,l],hp.1.2.trans_lt r⟩,hp.2.1⟩
  have d : slope W =ᵐ[μ.restrict S] Z := by
    filter_upwards [ae_restrict_mem c.measurableSet,ae_restrict_of_ae (contact w h.lip),
      slope_admissible h] with p hp eq z
    exact (eq (y hp)).trans z
  have q : Feasible W := by
    filter_upwards [(ae_restrict_iff' c.measurableSet).mp d,contact w s.loc,
      s.cone.feasible s.loc] with p hp eq g hz
    by_cases m : p ∈ S
    · rw [hp m]
      exact h.mem _
    rw [eq (off _ m)]
    exact g hz
  have f' (x z : ℝ) (hz : z ≤ 0) : W (x,z) = f x := by
    rw [← s.bottom x z hz]
    by_cases m : (x,z) ∈ S
    · exact (y m).trans (e _ ⟨m,Or.inr (Or.inr (Or.inl (le_antisymm hz m.2.1)))⟩)
    exact off _ m
  have a' : Patch.Admissible S U (field U) :=
    ⟨s.loc,s.flux.meas,s.flux.mem,s.flux.grad_on⟩
  have left : Patch.value S F (field U) = energy F S U :=
    integral_congr_ae ((slope_admissible a').mono fun _ eq => congrArg F eq.symm)
  have right : energy F S W = Patch.value S F Z :=
    integral_congr_ae (d.mono fun _ eq => congrArg F eq)
  exact left.trans_le ((s.replace c sub w q off f').2.trans_eq right)

end
end DiamondDimerizationEntropy.DimerPlane
