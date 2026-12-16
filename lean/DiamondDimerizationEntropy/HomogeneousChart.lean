module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HomogeneousChart.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogFirstVariation

/-! The triangular dimer corner from compact local minimality in
logarithmic coordinates and a strict competitor on every tested strip. -/

@[expose] public section
namespace DiamondDimerizationEntropy.HomogeneousChart
open Set MeasureTheory LogGeometry SlabIntegral LogFirstVariation
open AngularDomination AngularCorner AngularPenalty
noncomputable section

variable {u v D : ℝ} {h p q : ℝ → ℝ} {L : P → ℝ}

def flux (h : ℝ → ℝ) (s : ℝ) := s*deriv h s - h s

def Solves (L : P → ℝ) (h : ℝ → ℝ) : Prop :=
  Minimal L (deriv h) (flux h)

def Reserve (u v : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ R δ z, LogReserve.Strict u v R δ (deriv h) (flux h) z

theorem minimal_congr (opt : Solves L h)
    (eq : base p q =ᵐ[μ] base (deriv h) (flux h)) : Minimal L p q := by
  intro d hd ok
  obtain ⟨hi,hl⟩ := opt d hd (by
    filter_upwards [eq,ok] with x he hx
    rwa [he] at hx)
  have e : ReserveIntegral.change L weight (base p q) d =ᵐ[μ]
      ReserveIntegral.change L weight (base (deriv h) (flux h)) d := by
    filter_upwards [eq] with x he
    simp only [ReserveIntegral.change,he]
  exact ⟨hi.congr e.symm, by rw [integral_congr_ae e]; exact hl⟩

theorem estimate_on (huv : u < v) (hD : 0 ≤ D) (cost : Cost L D)
    (hl : LipschitzWith 1 h)
    (hg : ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ triangle)
    (opt : Solves L h) (hs : Reserve u v h)
    (mp : Measurable p) (mq : Measurable q)
    (bx : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (line : ∀ s ∈ Icc u v, s*p s-q s = h s)
    (ep : p =ᵐ[volume.restrict (Icc u v)] deriv h) :
    Estimate u v L p q := by
  classical
  obtain ⟨R,δ,z,hz⟩ := hs
  have md := measurable_deriv h
  let P' := (Icc u v).piecewise p (deriv h)
  let Q' := (Icc u v).piecewise q (flux h)
  have em : Measurable P' := mp.piecewise measurableSet_Icc md
  have en : Measurable Q' := mq.piecewise measurableSet_Icc
    ((measurable_id.mul md).sub hl.continuous.measurable)
  have eq (s) (hs : s ∈ Icc u v) : P' s = p s ∧ Q' s = q s :=
    ⟨piecewise_eq_of_mem _ _ _ hs,piecewise_eq_of_mem _ _ _ hs⟩
  have eq' : ∀ᵐ s : ℝ, (P' s,Q' s) = (deriv h s,flux h s) := by
    filter_upwards [ae_imp_of_ae_restrict ep] with s hse
    by_cases hin : s ∈ Icc u v
    · rw [(eq s hin).1,(eq s hin).2,← hse hin]
      unfold flux
      rw [← hse hin]
      exact Prod.ext rfl (show q s = s*p s-h s by linarith [line s hin])
    · simp only [P',Q',piecewise_eq_of_notMem _ _ _ hin]
  have e : base P' Q' =ᵐ[μ] base (deriv h) (flux h) :=
    Measure.quasiMeasurePreserving_fst.ae eq'
  have hx : ∀ s ∈ Icc u v, (P' s,Q' s) ∈ AngularCorner.triangle := by
    intro s hi
    rw [(eq s hi).1,(eq s hi).2]
    exact (bx s hi)
  have hf : ∀ᵐ s : ℝ, (P' s,Q' s) ∈ AngularCorner.triangle := by
    filter_upwards [eq',hg] with s hs hg'
    rw [hs]
    exact hg'
  have hz' : LogReserve.Strict u v R δ P' Q' z := by
    refine ⟨hz.size,hz.horizontal,hz.pos,hz.test,?_⟩
    filter_upwards [e,hz.field] with x he hx
    rwa [he]
  obtain ⟨C,hC,H⟩ := estimate huv hD cost em en hx hf (minimal_congr opt e) hz'
  refine ⟨C,hC,?_⟩
  intro y hy M hm h₁ h₂
  have hy' : admissible u v P' Q' y := by
    refine ⟨hy.1,hy.2.1,fun s hi => ?_⟩
    unfold atSlope
    rw [(eq s hi).1,(eq s hi).2]
    exact (hy.2.2 s hi)
  refine (H y hy' M hm h₁ h₂).trans (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hi
  simp only [change,atSlope,(eq s hi).1,(eq s hi).2]


theorem fan (hD : 0 ≤ D) (cost : Cost L D) (hf : StrictOffSides L)
    (hl : LipschitzWith 1 h) (hm : Monotone h) (hb : ∀ s, h s ≤ min s 0)
    (hleft : ∀ s ≤ -1, h s = s)
    (hg : ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ triangle)
    (opt : Solves L h)
    (strict : ∀ a b, -1 < a → a < b → -1 < h a → Reserve a b h)
    (s : ℝ) : h s = min s (-1) := by
  refine AngularDefect.fan_of_defect hD cost hf hl hm hb hleft hg ?_ s
  intro a b ha hb' hi p q
  exact estimate_on hb' hD cost hl hg opt (strict a b ha hb' hi)

end
end DiamondDimerizationEntropy.HomogeneousChart
