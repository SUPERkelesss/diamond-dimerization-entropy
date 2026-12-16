module

public import DiamondDimerizationEntropy.Characteristics
public import DiamondDimerizationEntropy.LogConvergence
public import DiamondDimerizationEntropy.LogScale
public import DiamondDimerizationEntropy.Corner

/-!
# A single barrier scale from a locally minimizing corner

The height on the upper half plane is expressed as a function of
(x,z). For compact comparisons the log coordinates are (x/z,log z).
Factorial dilation and the compact cover use the method of the ice
project's CornerBarrier and LogScale modules.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.CornerLimit
open Real Set Filter Topology MeasureTheory
open CornerScaling LimitSlopes Characteristics HomogeneousChart
open LogGeometry LogTranslate LogLocal LogCoordinates SlabIntegral AngularDomination
noncomputable section

def coords (H : Height) (x : P) : ℝ := H (toPlane x).1 (toPlane x).2

/-- Finite-scale data for the unmodified height near the sawtooth.
The last field concerns tests in a neighbourhood of the corner. -/
structure Data (H : Height) (L : P → ℝ) : Prop where
  hor : Horizontal H
  vert : Vertical H
  cone : Cone H
  order : Decreasing H
  boundary : LocalCorner H
  localMin : ∃ (d : LogGeometry.Field) (r : ℝ), 0 < r ∧ Admissible (coords H) d ∧
    ∀ K : Set P, IsCompact K → toPlane '' K ⊆ Metric.ball 0 r → Minimizes L K d

variable {H : Height} {L : P → ℝ} {D : ℝ}

def scaleIndex (n : ℕ) := log (Nat.factorial n : ℝ)

theorem diverges : Tendsto scaleIndex atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)

theorem scale_eq (n : ℕ) (x : P) :
    LogScale.scale (scaleIndex n) (coords H) x =
      dilation H n.factorial (toPlane x).1 (toPlane x).2 := by
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold LogScale.scale coords dilation
  rw [LogScale.coordinates,exp_neg,scaleIndex,exp_log hp]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,inv_mul_eq_div]

theorem profile_data (h : Data H L) :
    LipschitzWith 1 (profile H) ∧ Monotone (profile H) ∧
    (∀ s, profile H s ≤ min s 0) ∧ (∀ s ≤ -1, profile H s = s) ∧
    (∀ᵐ s : ℝ, (deriv (profile H) s,flux (profile H) s) ∈ AngularCorner.triangle) := by
  have c := convergence h.order h.boundary
  have co := cone_limit c h.cone
  obtain ⟨hl,hm⟩ := profile_horizontal (horizontal c h.hor)
  exact ⟨hl,hm,fun s => (limit_bounds c h.boundary s 1 zero_le_one).2,
    fun _ hs => frozen c h.boundary co hs,
    slopes co (profile_formula h.order h.boundary h.hor h.vert) hl hm⟩

theorem profile_eq (h : Data H L) (hD : 0 ≤ D) (cost : Cost L D)
    (hf : AngularCorner.StrictOffSides L) (s : ℝ) :
    profile H s = min s (-1) := by
  obtain ⟨hl,hm,hb,hleft,he⟩ := profile_data h
  apply DimerFan.fan hD cost hf hl hm hb hleft he _ s
  obtain ⟨d,r,hr,adm,minimal⟩ := h.localMin
  have hu (n) := LogScale.admissible (scaleIndex n) adm
  have mg : Measurable (flux (profile H)) :=
    (measurable_id.mul (measurable_deriv _)).sub hl.continuous.measurable
  have hv : Admissible (LogRamp.lift (profile H))
      (base (deriv (profile H)) (flux (profile H))) :=
    ⟨LogRamp.lift_lip hl,
      ((measurable_deriv _).comp measurable_fst).prodMk (mg.comp measurable_fst),
      LogRamp.lift_gradient hl,Measure.quasiMeasurePreserving_fst.ae he⟩
  apply LogStability.stable cost hu hv _ (LogScale.expanding diverges hr minimal)
  apply LogConvergence.locally_uniform (fun n => (hu n).1.continuous) hv.1.continuous
  · intro x
    simp only [scale_eq]
    have hz := exp_pos x.2
    have ht := convergence h.order h.boundary (x.1*exp x.2) (exp x.2) hz.le
    rw [profile_formula h.order h.boundary h.hor h.vert _ _ hz,
      mul_div_cancel_right₀ _ hz.ne'] at ht
    exact ht
  · intro x
    left
    intro i j hij
    simp only [scale_eq]
    exact h.order _ _ (exp_pos _).le _ _ (Nat.factorial_pos _) (Nat.factorial_pos _)
      (Nat.factorial_dvd_factorial hij)

def Barrier (H : Height) (ρ : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 4*ρ → H x ρ ≤ min x (-ρ) + ρ/48

theorem eventual_barrier (h : Data H L) (hD : 0 ≤ D) (cost : Cost L D)
    (hf : AngularCorner.StrictOffSides L) :
    ∀ᶠ n : ℕ in atTop, Barrier H (1 / (Nat.factorial n : ℝ)) := by
  let U := fun n : ℕ => {x : ℝ | dilation H (Nat.factorial n) x 1 < min x (-1) + 1/48}
  have ho (n : ℕ) : IsOpen (U n) := by
    have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hr : Horizontal (dilation H n.factorial) := by
      intro z hz x y hxy
      obtain ⟨a,b⟩ := h.hor (z/n.factorial) (by positivity) _ _
        (div_le_div_of_nonneg_right hxy hp.le)
      unfold dilation
      rw [← mul_sub]
      refine ⟨mul_nonneg hp.le a, (mul_le_mul_of_nonneg_left b hp.le).trans ?_⟩
      rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
    exact isOpen_lt (profile_horizontal hr).1.continuous
      ((continuous_id.min continuous_const).add continuous_const)
  have mono : Monotone U := by
    intro i j hij x hx
    exact lt_of_le_of_lt (h.order x 1 zero_le_one _ _ (Nat.factorial_pos i)
      (Nat.factorial_pos j) (Nat.factorial_dvd_factorial hij)) hx
  have cover : Icc (-4 : ℝ) 4 ⊆ ⋃ n, U n := by
    intro x _
    have ht : profile H x < min x (-1) + 1/48 := by
      rw [profile_eq h hD cost hf x]
      linarith
    exact mem_iUnion.mpr (((convergence h.order h.boundary x 1 zero_le_one).eventually_lt_const ht).exists)
  obtain ⟨i,hi⟩ := isCompact_Icc.elim_directed_cover U ho cover mono.directed_le
  filter_upwards [eventually_ge_atTop i] with n hn
  intro x hx
  let k := (Nat.factorial n : ℝ)
  have hp : 0 < k := by unfold k; exact_mod_cast Nat.factorial_pos n
  have he : |x*k| ≤ 4 := by
    rw [abs_mul,abs_of_pos hp]
    exact (le_div_iff₀ hp).mp (by simpa only [← mul_div_assoc,mul_one] using hx)
  have ht : dilation H n.factorial (x*k) 1 < min (x*k) (-1) + 1/48 :=
    mono hn (hi (abs_le.mp he))
  change k * H ((x*k)/k) (1/k) < _ at ht
  rw [mul_div_cancel_right₀ _ hp.ne'] at ht
  apply le_of_mul_le_mul_left _ hp
  change k * H x (1/k) ≤ k * (min x (-(1/k)) + (1/k)/48)
  rw [mul_add,mul_min_of_nonneg _ _ hp.le,mul_neg,mul_div_cancel₀ _ hp.ne',
    ← mul_div_assoc,mul_div_cancel₀ _ hp.ne',mul_comm k x]
  exact ht.le

/-- The barrier used in Section 7 can be taken on an arbitrarily
small box. The statement controls the whole horizontal segment. -/
theorem small_barrier (h : Data H L) (hD : 0 ≤ D) (cost : Cost L D)
    (hf : AngularCorner.StrictOffSides L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ < δ ∧
      ∀ x : ℝ, |x| ≤ 4*ρ → H x ρ ≤ x/2 - ρ/24 - 5/12*ρ := by
  have tz := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp factorial_tendsto_atTop
  obtain ⟨n,hn,hb⟩ := ((tz.eventually_lt_const (show 0 < δ/4 by positivity)).and
    (eventual_barrier h hD cost hf)).exists
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  change 1/(n.factorial : ℝ) < δ/4 at hn
  refine ⟨1/n.factorial,by positivity,by linarith,fun x hx => ?_⟩
  exact (hb x hx).trans (le_trans (by linarith [show (0:ℝ) < 1/n.factorial by positivity])
    (Corner.plane_clearance _ _))

end
end DiamondDimerizationEntropy.CornerLimit
