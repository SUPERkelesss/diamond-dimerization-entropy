module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogLocal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.WeakExchange
public import DiamondDimerizationEntropy.LogClamp
public import DiamondDimerizationEntropy.LogCoincidence
public import DiamondDimerizationEntropy.ReserveIntegral

/-!
The local comparison tested on a clamped competitor. The compact set
bounds the support of the gradient change, including in its interior.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.LogLocal
open Set MeasureTheory Filter Topology LogGeometry SlabIntegral
open AngularDomination WeakEnergy
noncomputable section

def Minimizes (L : P → ℝ) (K : Set P) (d : LogGeometry.Field) : Prop :=
  ∀ z, LogClamp.TestOn K z → (∀ᵐ x ∂μ, d x+z x ∈ AngularCorner.triangle) →
    0 ≤ ∫ x, ReserveIntegral.change L weight d z x ∂μ

def Admissible (U : P → ℝ) (d : LogGeometry.Field) : Prop :=
  LocallyLipschitz U ∧ Measurable d ∧ IsGradient U d ∧ ∀ᵐ x ∂μ, d x ∈ AngularCorner.triangle

variable {ε : ℝ} {U V : P → ℝ} {d e z : LogGeometry.Field}
  {K A : Set P} {L : P → ℝ}

theorem compact_triangle : IsCompact AngularCorner.triangle := by
  have h : IsClosed AngularCorner.triangle :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
       (isClosed_le (continuous_fst.sub continuous_snd) continuous_const))
  apply (isCompact_Icc (a := ((-1,-1) : P)) (b := (1,1))).of_isClosed_subset h
  intro x hx
  obtain ⟨a,b⟩ := bounds_of_mem hx
  rw [abs_le] at a b
  exact ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩

theorem integrable_weight (hk : IsCompact K) : Integrable (K.indicator weight) μ := by
  have cw : Continuous weight := by unfold weight; fun_prop
  exact (cw.continuousOn.integrableOn_compact hk).integrable_indicator hk.measurableSet

theorem change (cl : Continuous L) (hk : IsCompact K) (hm : MeasurableSet A) (sub : A ⊆ K)
    (md : Measurable d) (me : Measurable e) (hd : ∀ᵐ x ∂μ, d x ∈ AngularCorner.triangle)
    (he : ∀ᵐ x ∂μ, e x ∈ AngularCorner.triangle)
    (hin : ∀ᵐ x ∂μ, x ∈ A → d x + z x = e x)
    (hout : ∀ᵐ x ∂μ, x ∉ A → z x = 0) :
    Integrable (ReserveIntegral.change L weight d z) μ ∧
    (∫ x, ReserveIntegral.change L weight d z x ∂μ) =
      value μ L e (A.indicator (K.indicator weight)) -
      value μ L d (A.indicator (K.indicator weight)) := by
  let w := A.indicator (K.indicator weight)
  have i := (integrable_weight hk).indicator hm
  have id' := WeakEnergy.integrable compact_triangle cl md hd i
  have ie := WeakEnergy.integrable compact_triangle cl me he i
  have eq : ReserveIntegral.change L weight d z =ᵐ[μ]
      (fun x => w x * L (e x) - w x * L (d x)) := by
    filter_upwards [hin,hout] with x hi ho
    by_cases hx : x ∈ A
    · simp only [ReserveIntegral.change,hi hx,w,indicator_of_mem hx,indicator_of_mem (sub hx),
        mul_sub]
    · simp [ReserveIntegral.change,ho hx,w,indicator_of_notMem hx]
  exact ⟨(ie.sub id').congr eq.symm,(integral_congr_ae eq).trans (integral_sub ie id')⟩

def active (K : Set P) (U V : P → ℝ) (ε : ℝ) := K ∩ {x | ε < |V x-U x|}

theorem measurable_active (hk : IsCompact K) (cu : Continuous U) (cv : Continuous V)
    (ε : ℝ) : MeasurableSet (active K U V ε) :=
  hk.measurableSet.inter (isOpen_lt continuous_const (cv.sub cu).abs).measurableSet

theorem clamped (cl : Continuous L) (hk : IsCompact K)
    (hu : Admissible U d) (hv : Admissible V e)
    (opt : Minimizes L K d) (hε : 0 ≤ ε)
    (hbd : ∀ x ∈ frontier K, ∀ᶠ y in 𝓝 x, |V y - U y| ≤ ε) :
    value μ L d ((active K U V ε).indicator (K.indicator weight)) ≤
    value μ L e ((active K U V ε).indicator (K.indicator weight)) := by
  obtain ⟨lu,md,du,hd⟩ := hu
  obtain ⟨lv,me,dv,he⟩ := hv
  let z := K.indicator (fun x => if ε < |V x - U x| then e x - d x else 0)
  have test : LogClamp.TestOn K z :=
    LogClamp.onSet lu lv md me du dv hε K hk hbd
  have out (x) (h : x ∉ K) : z x = 0 := indicator_of_notMem h _
  have hi (x) (h : x ∈ active K U V ε) : d x+z x=e x := by
    rw [show z x=e x-d x by simp only [z,indicator_of_mem h.1,ite_eq_left (show ε < |V x - U x| from h.2)]]
    exact add_sub_cancel _ _
  have ho (x) (h : x ∉ active K U V ε) : z x = 0 := by
    by_cases h' : x ∈ K
    · simp only [z,indicator_of_mem h',ite_eq_right (show ¬ε < |V x-U x| from
        fun hl => h ⟨h',hl⟩)]
    exact out x h'
  have hn := opt z test (by
    filter_upwards [hd,he] with x hx hy
    by_cases h : x ∈ active K U V ε
    · rwa [hi x h]
    · rwa [ho x h,add_zero])
  have m := measurable_active hk lu.continuous lv.continuous ε
  have h := change (z := z) cl hk m inter_subset_left md me hd he
    (.of_forall hi) (.of_forall ho)
  rw [h.2] at hn
  exact sub_nonneg.mp hn

end
end DiamondDimerizationEntropy.LogLocal
