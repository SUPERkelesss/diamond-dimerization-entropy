module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularPenalty.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FunctionalChart
public import DiamondDimerizationEntropy.CostSeparation

/-!
Convexity of the angular perturbation problem. A trial has coordinates
(d,w), hence changes the two slopes by (d,s*d+w). The obstruction to
being an averaged derivative is the pair (∫ d, w - primitive d).
-/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularPenalty
open MeasureTheory Set AngularDomination AngularPrimitive AngularCorner
noncomputable section

abbrev Change := (ℝ → ℝ) × (ℝ → ℝ)

def atSlope (p q : ℝ → ℝ) (y : Change) (s : ℝ) :=
  (p s+y.1 s, q s+s*y.1 s+y.2 s)

def admissible (u v : ℝ) (p q : ℝ → ℝ) (y : Change) : Prop :=
  Measurable y.1 ∧ Measurable y.2 ∧ ∀ s ∈ Icc u v, atSlope p q y s ∈ triangle

def change (L : ℝ × ℝ → ℝ) (p q : ℝ → ℝ) (y : Change) (s : ℝ) :=
  L (atSlope p q y s) - L (p s,q s)

def energy (u v : ℝ) (L : ℝ × ℝ → ℝ) (p q : ℝ → ℝ) (y : Change) :=
  ∫ s in Icc u v, change L p q y s

/-- Quantitative first variation on a compact angular interval. -/
def Estimate (u v : ℝ) (L : ℝ × ℝ → ℝ) (p q : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ y, admissible u v p q y → ∀ M : ℝ, 0 ≤ M →
      |∫ x in Icc u v, y.1 x| ≤ M →
      (∀ s ∈ Icc u v, |y.2 s - primitive u y.1 s| ≤ M) →
      -C*M ≤ energy u v L p q y

variable {u v D : ℝ} {p q : ℝ → ℝ} {L : ℝ × ℝ → ℝ} {y z : Change}

theorem bounds (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (hy : admissible u v p q y) : BoundedOn u v y.1 ∧ BoundedOn u v y.2 := by
  have hd (s : ℝ) (hs : s ∈ Icc u v) : |y.1 s| ≤ 2 := by
    have x : |p s + y.1 s| ≤ 1 := (bounds_of_mem (hy.2.2 s hs)).1
    have t : |p s| ≤ 1 := (bounds_of_mem (base s hs)).1
    rw [show y.1 s = (p s + y.1 s) - p s by ring]
    linarith [abs_sub (p s + y.1 s) (p s)]
  refine ⟨⟨_,hd⟩,2 + (|u|+|v|)*(2),?_⟩
  intro s hs
  have x : |q s + s*y.1 s + y.2 s| ≤ 1 := (bounds_of_mem (hy.2.2 s hs)).2
  have t : |q s| ≤ 1 := (bounds_of_mem (base s hs)).2
  have hs' : |s| ≤ |u|+|v| := abs_le.mpr
    ⟨by linarith [hs.1,neg_le_abs u,abs_nonneg v],by linarith [hs.2,le_abs_self v,abs_nonneg u]⟩
  have hmul := mul_le_mul hs' (hd s hs) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hmul
  have h := abs_sub (q s+s*y.1 s+y.2 s) (q s+s*y.1 s)
  rw [add_sub_cancel_left] at h
  exact h.trans (by linarith [abs_add_le (q s) (s*y.1 s)])

theorem integrable (cost : Cost L D) (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle) (hy : admissible u v p q y) :
    IntegrableOn (change L p q y) (Icc u v) := by
  have mat : Measurable (atSlope p q y) :=
    (mp.add hy.1).prodMk ((mq.add (measurable_id.mul hy.1)).add hy.2.1)
  have mc : Measurable (change L p q y) :=
    (cost.continuous.measurable.comp mat).sub (cost.continuous.measurable.comp (mp.prodMk mq))
  apply IntegrableOn.of_bound measure_Icc_lt_top mc.aestronglyMeasurable D
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs,abs_le]
  unfold change
  exact ⟨by linarith [cost.oscillation _ (base s hs) _ (hy.2.2 s hs)],
    cost.oscillation _ (hy.2.2 s hs) _ (base s hs)⟩

private theorem mix (p q : ℝ → ℝ) (y z : Change) (s : ℝ) {l r : ℝ} (h : l+r = 1) :
    atSlope p q (l • y + r • z) s =
      l • atSlope p q y s + r • atSlope p q z s := by
  have e : l = 1-r := by linarith
  rw [e]
  ext <;> simp [atSlope] <;> ring

theorem convex (cost : Cost L D) (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle) :
    ConvexOn ℝ {y | admissible u v p q y} (energy u v L p q) := by
  have hc : Convex ℝ {y | admissible u v p q y} := by
    intro x hx y hy l r hl hr he
    change admissible u v p q x at hx
    change admissible u v p q y at hy
    refine ⟨(hx.1.const_smul l).add (hy.1.const_smul r),
      (hx.2.1.const_smul l).add (hy.2.1.const_smul r),fun s hs => ?_⟩
    rw [mix p q x y s he]
    exact cost.convex.1 (hx.2.2 s hs) (hy.2.2 s hs) hl hr he
  refine ⟨hc,?_⟩
  intro x hx y hy l r hl hr he
  have hi {z : Change} (hz : admissible u v p q z) := integrable cost mp mq base hz
  have h₁ := (hi hx).const_mul l
  have h₂ := (hi hy).const_mul r
  unfold energy
  rw [smul_eq_mul,smul_eq_mul,← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  apply setIntegral_mono_on (hi (hc hx hy hl hr he)) (h₁.add h₂) measurableSet_Icc
  intro s hs
  simp only [Pi.add_apply,change,mix p q x y s he]
  have h := cost.convex.2 (hx.2.2 s hs) (hy.2.2 s hs) hl hr he
  rw [smul_eq_mul,smul_eq_mul] at h
  linarith [congrArg (fun t : ℝ => t * L (p s,q s)) he]

/-- The epigraph is pushed forward through the linear map of defects. -/
def graph {E : Type*} [AddCommMonoid E] [Module ℝ E] (T : Change →ₗ[ℝ] E)
    (u v : ℝ) (p q : ℝ → ℝ) (L : ℝ × ℝ → ℝ) : Set (E × ℝ) :=
  {z | ∃ y, admissible u v p q y ∧ z.1 = T y ∧ energy u v L p q y ≤ z.2}

theorem convex_graph {E : Type*} [AddCommMonoid E] [Module ℝ E] (T : Change →ₗ[ℝ] E)
    (cost : Cost L D) (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle) :
    Convex ℝ (graph T u v p q L) := by
  have H := convex cost mp mq base
  rintro x ⟨y,hy,ey,ly⟩ x' ⟨z,hz,ez,lz⟩ l r hl hr he
  refine ⟨l • y + r • z,H.1 hy hz hl hr he,?_,(H.2 hy hz hl hr he).trans ?_⟩
  · simp only [Prod.fst_add,Prod.smul_fst,ey,ez,map_add,map_smul]
  · exact add_le_add (mul_le_mul_of_nonneg_left ly hl) (mul_le_mul_of_nonneg_left lz hr)

end
end DiamondDimerizationEntropy.AngularPenalty
