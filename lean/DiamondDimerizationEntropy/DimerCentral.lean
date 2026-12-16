module

public import DiamondDimerizationEntropy.DimerOrder
public import DiamondDimerizationEntropy.PlaneExtend
public import DiamondDimerizationEntropy.PlanePaste

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

/-- The centered period contains both compact angular tests and the
comparison rectangles straddling the old origin. -/
def central : Set P := Icc (-(1:ℝ)/2) (1/2) ×ˢ Ici (0:ℝ)

theorem central_meas : MeasurableSet central := measurableSet_Icc.prod measurableSet_Ici

theorem central_measure :
    μ.restrict central = μ.restrict (Ico (-(1:ℝ)/2) (-1/2+1) ×ˢ Ioi (0:ℝ)) := by
  unfold central μ
  rw [show (-1/2:ℝ)+1 = 1/2 by norm_num,← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := -(1:ℝ)/2) (b := 1/2)),
    Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0:ℝ)))]

theorem central_energy (l : Lip 2 1 U) (h : Period 1 m U) :
    (FiniteCost F central U ↔ FiniteCost F (cell 1) U) ∧
    energy F central U = energy F (cell 1) U := by
  have i := h.finite_shift zero_lt_one material l (-1/2)
  have e := h.energy_shift_eq zero_lt_one material l (-1/2)
  unfold FiniteCost IntegrableOn energy
  rw [central_measure]
  exact ⟨i,e⟩

/-- Contact locality without needing the heights to have the same
Lipschitz constant. -/
theorem contact (u : LocallyLipschitz U) (v : LocallyLipschitz V) :
    ∀ᵐ p ∂μ, U p = V p → slope U p = slope V p := by
  filter_upwards [LogMin.ae_diff (u.min v),grad_slope u,grad_slope v] with p d a b e
  have q := Patch.grad_match d a (fun x => min_le_left (U x) (V x)) (min_eq_left e.le)
  have r := Patch.grad_match d b (fun x => min_le_right (U x) (V x)) (min_eq_right e.ge)
  exact Prod.ext (q.1.unique r.1) (neg_injective (q.2.unique r.2))

theorem central_feasible (h : Period 1 m U)
    (a : ∀ᵐ p ∂μ, p ∈ central → 0 < p.2 → slope U p ∈ triangle) : Feasible U := by
  have t : ∀ᵐ p ∂μ, ∀ k : ℤ, (p.1-(k:ℝ),p.2) ∈ central →
      0 < p.2 → slope U (p.1-k,p.2) ∈ triangle := by
    rw [ae_all_iff]
    exact fun k => ((measurePreserving_sub_right volume (k:ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))).quasiMeasurePreserving.ae a
  filter_upwards [t] with x hx hz
  have hp : Function.Periodic (fun y => slope U (y,x.2)) 1 := fun y => h.slope_add y _
  let k := ⌊x.1+1/2⌋
  have l : (k:ℝ) ≤ x.1+1/2 := Int.floor_le _
  have r : x.1+1/2 < k+1 := Int.lt_floor_add_one _
  have z := hx k ⟨⟨by linarith,by linarith⟩,hz.le⟩ hz
  have e := (hp.int_mul k).sub_eq x.1
  simp only [mul_one] at e
  rwa [e] at z

theorem Solved.central_test (s : Solved f U) (l : Lip 2 1 V) (c : Secant V)
    (e : ∀ z, V (1/2,z) = V (-1/2,z)+1/4)
    (b : Fixed f V) (fi : FiniteCost F central V) :
    energy F central U ≤ energy F central V := by
  obtain ⟨W,u,p,r⟩ := exists_periodic (l := -1/2) (d := 1/4) zero_lt_one V
    (fun x _ y _ => l.x x y) (fun x _ => l.z x)
    (by rw [show (-1/2:ℝ)+1 = 1/2 by norm_num]; exact e)
  have br : Fixed f W := by
    have pw : Period 1 (1/4) (fun p : P => W (p.1,0)) := fun x _ => p x 0
    have pu : Period 1 (1/4) (fun p : P => U (p.1,0)) := fun x _ => s.period x 0
    have q := pw.eq_of_Ico pu (l := -1/2) zero_lt_one (fun x hx _ =>
      (r x (Ico_subset_Icc_self hx) 0).trans ((b x).trans (s.trace x).symm))
    exact fun x => (congrFun q (x,0)).trans (s.trace x)
  rw [show (-1/2:ℝ)+1 = 1/2 by norm_num] at r
  have a := u.loc material.x.le material.z.le
  have v := l.loc material.x.le material.z.le
  have d := contact a v
  have h : Feasible W := by
    apply central_feasible p
    filter_upwards [d,c.feasible v] with x dx cx hx hz
    rw [dx (r x.1 hx.1 x.2)]
    exact cx hz
  have eq : cost F W =ᵐ[μ.restrict central] cost F V := by
    filter_upwards [ae_restrict_mem central_meas,ae_restrict_of_ae d] with x hx dx
    exact congrArg F (dx (r x.1 hx.1 x.2))
  have iw := (central_energy u p).1.mp (Integrable.congr fi eq.symm)
  have ev : energy F central W = energy F central V := integral_congr_ae eq
  rw [(central_energy s.lip s.period).2,← ev]
  exact (s.optimal W ⟨u,h.secant a,p,br,iw⟩).trans_eq (central_energy u p).2.symm

end
end DiamondDimerizationEntropy.DimerPlane
