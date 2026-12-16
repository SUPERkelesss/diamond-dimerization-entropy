module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The triangular slope test

The averages are integrals against the pushforward of normalized
area in a strip. No pointwise convergence of gradients is required.
The construction of the height and the production of the signed
competitor are in the manuscript.
-/
@[expose] public section

namespace DiamondDimerizationEntropy.Corner

open MeasureTheory Filter Topology

/-- The response bound from the four occupancies alone. -/
theorem response_lower {a₀ a₁ a₂ p : ℝ} (h : a₀ + a₁ + a₂ + p = 1) (hn : 0 ≤ a₂) :
    a₁ - a₂ - 2 / 3 * (1 - p) ≤ (1 - p) / 3 - a₀ := by
  linarith

/-- On one sloping side the height-difference Jacobian is zero.
The same conclusion holds on the other side. -/
theorem wedge_zero {p₁ p₂ j₁ j₂ : ℝ}
    (he : (p₁ = p₂ ∧ j₁ = j₂) ∨
          (p₁+j₁ = 1 ∧ p₂+j₂ = 1) ∨ (p₁-j₁ = 1 ∧ p₂-j₂ = 1)) :
    (1-(p₁+p₂)/2) * (-j₁+j₂) - ((j₁+j₂)/2) * (p₁-p₂) = 0 := by
  rcases he with ⟨rfl,rfl⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · ring
  · rw [show j₁ = 1-p₁ by linarith, show j₂ = 1-p₂ by linarith]
    ring
  · rw [show j₁ = p₁-1 by linarith, show j₂ = p₂-1 by linarith]
    ring

/-- The worst clearance of the comparison plane at the top of the box. -/
theorem plane_clearance (x ρ : ℝ) :
    min x (-ρ) + ρ/24 ≤ x/2 - ρ/24 - 5/12*ρ := by
  rcases le_total x (-ρ) with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

section Strip
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {r p j : X → ℝ}

theorem endpoint_minorant (hr : Continuous r) (hp : Continuous p)
    (hp0 : ∀ x, 0 ≤ p x) (hbound : ∀ x, -1 ≤ r x)
    (hzero : ∀ x, p x = 0 → 0 ≤ r x) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, -ε - C * p x ≤ r x := by
  let bad := {x | r x ≤ -ε}
  by_cases hb : bad.Nonempty
  · have hc : IsCompact bad := (isClosed_le hr continuous_const).isCompact
    obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn hb hp.continuousOn
    have hpy : 0 < p y := by
      change r y ≤ -ε at hy
      exact lt_of_le_of_ne (hp0 _) (fun h => by linarith [hzero y h.symm])
    refine ⟨(p y)⁻¹, inv_nonneg.mpr hpy.le, ?_⟩
    intro x
    by_cases hx : x ∈ bad
    · have h := mul_le_mul_of_nonneg_left (show p y ≤ p x from hm hx) (inv_nonneg.mpr hpy.le)
      rw [inv_mul_cancel₀ hpy.ne'] at h
      linarith [hbound x]
    · change ¬r x ≤ -ε at hx
      linarith [mul_nonneg (inv_nonneg.mpr hpy.le) (hp0 x)]
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hn : ¬ r x ≤ -ε := fun h => hb ⟨x,h⟩
    linarith

variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]

theorem int_cont {ν : Measure X} [IsProbabilityMeasure ν] (hr : Continuous r) :
    Integrable r ν := by
  simpa using hr.continuousOn.integrableOn_compact (μ := ν) isCompact_univ

theorem endpoint_limit (hr : Continuous r) (hp : Continuous p)
    (hp0 : ∀ x, 0 ≤ p x) (hbound : ∀ x, -1 ≤ r x)
    (hzero : ∀ x, p x = 0 → 0 ≤ r x)
    (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)]
    (h : Tendsto (fun n => ∫ x, p x ∂ν n) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, -ε ≤ ∫ x, r x ∂ν n := by
  obtain ⟨C,_,hc⟩ := endpoint_minorant hr hp hp0 hbound hzero (half_pos he)
  have ht : Tendsto (fun n => C * ∫ x, p x ∂ν n) atTop (𝓝 0) := by
    simpa using h.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with n hn
  have hle := integral_mono (μ := ν n)
    ((integrable_const (-(ε/2))).sub ((int_cont hp).const_mul C)) (int_cont hr) hc
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (integrable_const _) ((int_cont hp).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at hle
  linarith

theorem middle_bound (hr : Continuous r) (hp : Continuous p) (hj : Continuous j)
    (hrel : ∀ x, j x - 2/3 * (1-p x) ≤ r x)
    (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)]
    (h : Tendsto (fun n => ∫ x, p x ∂ν n) atTop (𝓝 (1/2)))
    (hdrop : ∀ᶠ n in atTop, 5 / 12 ≤ ∫ x, j x ∂ν n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 1/12-ε ≤ ∫ x, r x ∂ν n := by
  filter_upwards [hdrop, h.eventually (lt_mem_nhds (show 1 / 2 - ε < (1 / 2 : ℝ) by linarith))]
    with n hdrop' hn
  have hle := integral_mono (μ := ν n)
    ((int_cont hj).sub (((integrable_const 1).sub (int_cont hp)).const_mul (2/3)))
    (int_cont hr) hrel
  simp only [Pi.sub_apply] at hle
  have hmul : Integrable (fun x => 2/3*(1-p x)) (ν n) :=
    ((integrable_const 1).sub (int_cont hp)).const_mul _
  rw [integral_sub (int_cont hj) hmul,
      integral_const_mul, integral_sub (integrable_const _) (int_cont hp),
      integral_const,probReal_univ,one_smul] at hle
  linarith

/-- The total mean response has lower limit at least the width
of the inserted interval times 1/12. The three measures describe
the strips above the bottom portions of slopes zero, one and one half. -/
theorem corner_limit (hr : Continuous r) (hp : Continuous p) (hj : Continuous j)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hbound : ∀ x, -1 ≤ r x)
    (hzero : ∀ x, p x = 0 → 0 ≤ r x) (hone : ∀ x, p x = 1 → 0 ≤ r x)
    (hrel : ∀ x, j x - 2/3 * (1-p x) ≤ r x)
    (ν₀ ν₁ νJ : ℕ → Measure X)
    [∀ n, IsProbabilityMeasure (ν₀ n)] [∀ n, IsProbabilityMeasure (ν₁ n)]
    [∀ n, IsProbabilityMeasure (νJ n)]
    (h₀ : Tendsto (fun n => ∫ x, p x ∂ν₀ n) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => ∫ x, p x ∂ν₁ n) atTop (𝓝 1))
    (hJ : Tendsto (fun n => ∫ x, p x ∂νJ n) atTop (𝓝 (1/2)))
    (hdrop : ∀ᶠ n in atTop, 5 / 12 ≤ ∫ x, j x ∂νJ n)
    {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hsum : a + b + w = 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, w/12 - ε ≤
      a * (∫ x, r x ∂ν₀ n) + b * (∫ x, r x ∂ν₁ n) + w * (∫ x, r x ∂νJ n) := by
  have h₁' : Tendsto (fun n => ∫ x, 1 - p x ∂ν₁ n) atTop (𝓝 0) := by
    have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h₁
    simpa [integral_sub (integrable_const _) (int_cont hp)] using ht
  have e₀ := endpoint_limit hr hp hp0 hbound hzero ν₀ h₀ he
  have e₁ := endpoint_limit hr (continuous_const.sub hp) (fun x => sub_nonneg.mpr (hp1 x))
    hbound (fun x h => hone x (sub_eq_zero.mp h).symm) ν₁ h₁' he
  have eJ := middle_bound hr hp hj hrel νJ hJ hdrop he
  filter_upwards [e₀,e₁,eJ] with n u v s
  linarith [mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left v hb,
    mul_le_mul_of_nonneg_left s hw,congrArg (fun k => k * ε) hsum]

end Strip
/-- The reversed trial has excess at least that of the optimizer on
the negative initial slab. Only one trial of the background problem
at minus g is needed to compare the two floors. -/
theorem flip_bound {d g t Q r a b : ℝ} (hg : 0 < g) (ht : 0 ≤ t)
    (hflip : 0 ≤ -2*g*Q + t*(b-a))
    (hopt : a = d-g*r) (htrial : b ≤ d+g*r) :
    Q ≤ t*r := by
  have he : b-a ≤ 2*g*r := by linarith
  have hm := mul_le_mul_of_nonneg_left he ht
  apply le_of_mul_le_mul_left _ hg
  linarith

/-- The sign obstruction survives passage to a weak limit whenever
the measured integrals and the optimizing backgrounds converge. -/
theorem flip_limit {t I : ℝ} (ht : 0 ≤ t)
    (g Q d r a b : ℕ → ℝ) (hg : ∀ n, 0 < g n)
    (hflip : ∀ n, 0 ≤ -2*g n*Q n + t*(b n-a n))
    (hopt : ∀ n, a n = d n-g n*r n) (htrial : ∀ n, b n ≤ d n+g n*r n)
    (hr : Tendsto r atTop (𝓝 0)) (hQ : Tendsto Q atTop (𝓝 I)) :
    I ≤ 0 := by
  have h : Tendsto (fun n => t*r n) atTop (𝓝 0) := by simpa using hr.const_mul t
  exact le_of_tendsto_of_tendsto' hQ h
    (fun n => flip_bound (hg n) ht (hflip n) (hopt n) (htrial n))

end DiamondDimerizationEntropy.Corner
