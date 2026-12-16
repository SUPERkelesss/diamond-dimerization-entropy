import DiamondDimerizationEntropy.DimerDilation
import DiamondDimerizationEntropy.DimerRectangle
import DiamondDimerizationEntropy.PlaneLattice
import DiamondDimerizationEntropy.LogWeak
import Mathlib.Topology.UniformSpace.Ascoli

/-!
Least energy minimizers by compactness and lattice operations.
All comparisons below are one-sided. No uniqueness of heights is used.
The derivative tests use the project's physical and logarithmic plane lemmas.
-/
namespace DiamondDimerizationEntropy.ShortLeast
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope measurable_slope)
open TriangleHeight DimerPlane
open Fast (Candidate material)
open DimerCost (F F_continuous)
noncomputable section
variable {f g : ℝ → ℝ} {U V W : P → ℝ} {X : ℕ → P → ℝ}

private theorem test (u : ∀ n, Lip 2 1 (X n)) (v : Lip 2 1 V)
    (t : TendstoLocallyUniformly X V atTop) :
    WeakEnergy.Weak μ (fun n => slope (X n)) (slope V) := by
  intro l φ hφ
  have bd {Y : P → ℝ} (y : Lip 2 1 Y) (p : P) : |l (slope Y p)| ≤ ‖l‖ * 2 := by
    obtain ⟨a,b⟩ := y.mem material.x.le material.z.le p
    rw [← Real.norm_eq_abs]
    apply (l.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le a (b.trans (by norm_num))
  have loc := fun n => (u n).loc material.x.le material.z.le
  have lv := v.loc material.x.le material.z.le
  refine WeakTests.extend (f := fun n x => l (slope (X n) x)) (g := fun x => l (slope V x))
    (fun n => l.continuous.measurable.comp (measurable_slope (loc n)))
    (l.continuous.measurable.comp (measurable_slope lv))
    (fun n => ae_of_all _ (bd (u n))) (ae_of_all _ (bd v)) ?_ φ hφ
  intro ψ hψ sψ
  let dir : P := (l (1,0), -l (0,1))
  have parts {Y : P → ℝ} (y : LocallyLipschitz Y) :
      (∫ p, ψ p * l (slope Y p) ∂μ) = -(∫ p, lineDeriv ℝ ψ p dir * Y p ∂μ) := by
    rw [← (LogPartial.direction y hψ sψ dir).2.2]
    apply integral_congr_ae
    filter_upwards [LogMin.ae_diff y] with p hp
    have e : lineDeriv ℝ Y p dir = dir.1 * (slope Y p).1 - dir.2 * (slope Y p).2 := by
      have d : DifferentiableAt ℝ Y (p + (0:ℝ) • dir) := by simpa
      simpa only [lineDeriv,zero_smul,add_zero] using line_deriv d
    rw [e]
    congr 1
    have lin (a : P) : l a = l (1,0) * a.1 + l (0,1) * a.2 := by
      have q : a = a.1 • ((1,0) : P) + a.2 • ((0,1) : P) := by ext <;> simp
      exact (congrArg l q).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring)
    simp only [dir, lin (slope Y p),neg_mul,sub_neg_eq_add]
  simp_rw [fun n => parts (loc n), parts lv,
    (hψ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  apply Filter.Tendsto.neg
  apply LogWeak.compact_test (fun n => (loc n).continuous) lv.continuous t
  · exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  · let ev : StrongDual ℝ P → ℝ := fun L => L dir
    change HasCompactSupport (ev ∘ fderiv ℝ ψ)
    exact (sψ.fderiv ℝ).comp_left rfl

private theorem closed_solution (u : ∀ n, Solved f (X n))
    (t : TendstoLocallyUniformly X V atTop) : Solved f V := by
  have pt (p : P) := t.tendstoLocallyUniformlyOn.tendsto_at (mem_univ p)
  have v := Lip.limit (fun n => (u n).lip) pt
  have c : Secant V := fun p q hp hq =>
    le_of_tendsto ((pt q).sub (pt p)) (.of_forall fun n => (u n).cone p q hp hq)
  have pv : Period 1 (1/4) V := fun x z =>
    tendsto_nhds_unique_of_forall (pt (x+1,z)) ((pt (x,z)).add_const _) (fun n => (u n).period x z)
  have bv (x z) (hz : z ≤ (0:ℝ)) : V (x,z) = f x :=
    tendsto_nhds_unique_of_forall (pt (x,z)) tendsto_const_nhds (fun n => (u n).bottom x z hz)
  have wk := test (fun n => (u n).lip) v t
  have ind (D : Set P) (φ ψ : P → ℝ) :
      (fun p => D.indicator φ p * ψ p) = D.indicator (fun p => φ p * ψ p) := by
    ext p
    by_cases h : p ∈ D <;> simp [h]
  have w : WeakEnergy.Weak (μ.restrict (cell 1)) (fun n => slope (X n)) (slope V) := by
    intro l φ i
    have h := wk l _ (IntegrableOn.integrable_indicator i (cell_measurable 1))
    simpa only [ind,integral_indicator (cell_measurable 1)] using h
  have tri {Y} (a : Secant Y) (b : LocallyLipschitz Y) :
      ∀ᵐ p ∂μ.restrict (cell 1), slope Y p ∈ triangle := by
    filter_upwards [ae_restrict_of_ae (a.feasible b),ae_restrict_mem (cell_measurable 1)]
      with p hp h using hp h.2
  have lv := v.loc material.x.le material.z.le
  have bound : FiniteCost F (cell 1) V ∧ energy F (cell 1) V ≤ energy F (cell 1) (X 0) := by
    apply of_local_bounds material v (cell_measurable 1)
    intro D sub md hD
    have i : Integrable (D.indicator (fun _ => (1:ℝ))) (μ.restrict (cell 1)) :=
      (integrableOn_const ((Measure.restrict_apply_le _ _).trans_lt hD).ne).integrable_indicator md
    have val (Y : P → ℝ) :
        WeakEnergy.value (μ.restrict (cell 1)) F (slope Y) (D.indicator (fun _ => (1:ℝ))) =
          energy F D Y := by
      simp only [WeakEnergy.value,ind,one_mul,integral_indicator md,
        Measure.restrict_restrict_of_subset sub,energy,cost,Function.comp_apply]
    by_contra! e
    obtain ⟨n,hn⟩ := (WeakEnergy.lower LogLocal.compact_triangle F_continuous DimerCost.F_convex
      (measurable_slope lv) (tri c lv) (fun n => measurable_slope (u n).loc)
      (fun n => tri (u n).cone (u n).loc) w i (ae_of_all _ (indicator_nonneg (fun _ _ => zero_le_one)))
      (half_pos (sub_pos.mpr e))).exists
    rw [val,val] at hn
    have a : energy F D (X n) ≤ energy F (cell 1) (X n) :=
      setIntegral_mono_set (u n).finite (.of_forall (nonnegative material (u n).lip)) (.of_forall sub)
    linarith only [hn,e,a,(u n).optimal _ (u 0).toCandidate]
  exact ⟨⟨⟨v,c,pv,fun x => bv x 0 le_rfl,bound.1⟩,fun Y y =>
    bound.2.trans ((u 0).optimal Y y)⟩,bv⟩


def solutions (f : ℝ → ℝ) : Set (P → ℝ) := {Y | Solved f Y}

theorem compact (f : ℝ → ℝ) : IsCompact (solutions f) := by
  let S : Set C(P,ℝ) := {Y | Solved f Y}
  have c : IsCompact S := by
    rw [isCompact_iff_isSeqCompact]
    intro X hx
    have a : ∀ n, Solved f (X n) := hx
    obtain ⟨σ,hs,U,lu,t⟩ := HeightCompact.extract (H:=fun n => (X n : P → ℝ))
      (fun n => (a n).lip.lipschitz material.x.le material.z.le) (M:=|f 0|)
      (fun n => by change |X n (0,0)| ≤ _; rw [(a n).trace])
    refine ⟨⟨U,lu.continuous⟩, closed_solution (fun n => a (σ n)) t, σ, hs, ?_⟩
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (tendstoLocallyUniformly_iff_forall_isCompact.mp t)
  have e : solutions f = (fun Y : C(P,ℝ) => (Y : P → ℝ)) '' S := by
    ext Y
    constructor
    · intro h
      exact ⟨⟨Y,(show Solved f Y from h).loc.continuous⟩,h,rfl⟩
    · rintro ⟨Z,h,rfl⟩
      exact h
  rw [e]
  exact c.image (continuous_pi fun p => continuous_eval_const p)

theorem min_solved (s : Solved f U) (v : Solved g V) (bd : f ≤ g) :
    Solved f (U ⊓ V) := by
  obtain ⟨fm,fx,eq⟩ := lattice material s.lip v.lip s.finite v.finite
  have b (x z : ℝ) (hz : z ≤ 0) : (U ⊓ V) (x,z) = f x := by
    simp only [Pi.inf_apply,s.bottom x z hz,v.bottom x z hz,inf_eq_left.mpr (bd x)]
  have m : Candidate f (U ⊓ V) := by
    refine ⟨s.lip.min v.lip,?_,?_,fun x => b x 0 le_rfl,fm⟩
    · intro p q hp hq
      rw [sub_le_iff_le_add,Pi.inf_apply,Pi.inf_apply,add_min]
      exact min_le_min (sub_le_iff_le_add.mp (s.cone p q hp hq))
        (sub_le_iff_le_add.mp (v.cone p q hp hq))
    · intro x z
      simp only [Pi.inf_apply,s.period x z,v.period x z,min_add_add_right]
  have a : Candidate g (U ⊔ V) := by
    refine ⟨s.lip.max v.lip,?_,?_,?_,fx⟩
    · intro p q hp hq
      rw [sub_le_iff_le_add,Pi.sup_apply,Pi.sup_apply,add_max]
      exact max_le_max (sub_le_iff_le_add.mp (s.cone p q hp hq))
        (sub_le_iff_le_add.mp (v.cone p q hp hq))
    · intro x z
      simp only [Pi.sup_apply,s.period x z,v.period x z,max_add_add_right]
    · intro x
      simp only [Pi.sup_apply,s.trace x,v.trace x,sup_eq_right.mpr (bd x)]
  refine ⟨⟨m,fun Y y => ?_⟩,b⟩
  linarith only [eq,s.optimal Y y,v.optimal _ a]

open ThermodynamicLimit

theorem exists_least (he : sIh ≤ sIc) (w : Candidate f V) :
    ∃ U, IsLeast (solutions f) U := by
  obtain ⟨U,s,_⟩ := obtain_solution he w (show Odd 1 from ⟨0,rfl⟩)
  let i₀ : ↥(solutions f) := ⟨U,s⟩
  have : Nonempty ↥(solutions f) := ⟨i₀⟩
  let t := fun i : ↥(solutions f) => solutions f ∩ Iic i.val
  have d : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨i.val ⊓ j.val,min_solved i.2 j.2 le_rfl⟩,
      fun X a => ⟨a.1,(show X ≤ i.val ⊓ j.val from a.2).trans inf_le_left⟩, fun X a => ⟨a.1,(show X ≤ i.val ⊓ j.val from a.2).trans inf_le_right⟩⟩
  have c : ∀ i, IsCompact (t i) := fun _ => (compact f).inter_right isClosed_Iic
  obtain ⟨Y,y⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t d
    (fun i => ⟨i.val,i.2,mem_Iic.mpr (le_refl i.val)⟩) c (fun i => (c i).isClosed)
  exact ⟨Y,(mem_iInter.mp y i₀).1,fun Z z => (mem_iInter.mp y ⟨Z,z⟩).2⟩

theorem below (ls : IsLeast (solutions f) U) (v : Solved g V) (h : f ≤ g) : U ≤ V :=
  (ls.2 (min_solved ls.1 v h)).trans inf_le_right

end
end DiamondDimerizationEntropy.ShortLeast
