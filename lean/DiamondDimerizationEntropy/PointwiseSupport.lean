module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PointwiseSupport.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularDomination
public import DiamondDimerizationEntropy.AngularCompletion
import all DiamondDimerizationEntropy.AngularSupport

/-!
Localization of the angular support inequality. Testing a constant
replacement on each measurable set suffices. We then take the common
full-measure set for a countable dense collection of replacements.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.PointwiseSupport
open MeasureTheory Set AngularSupport AngularDomination AngularPrimitive
open IntervalDensity AngularCorner
noncomputable section

variable {u v D : ℝ} {F G : Functional} {p q k g h : ℝ → ℝ} {L : Point → ℝ}

def Represents (u v : ℝ) (T : Functional) (f : ℝ → ℝ) : Prop :=
  ∀ y, Measurable y → BoundedOn u v y →
    T y = ∫ s in Icc u v, y s * f s

private theorem le_ae {μ : Measure ℝ} {d e : ℝ → ℝ}
    (md : Measurable d) (me : Measurable e)
    (hd : Integrable d μ) (he : Integrable e μ)
    (test : ∀ S, MeasurableSet S → (∫ s in S, d s ∂μ) ≤ (∫ s in S, e s ∂μ)) :
    ∀ᵐ s ∂μ, d s ≤ e s := by
  let S := {s | e s < d s}
  have hs : MeasurableSet S := measurableSet_lt me md
  have h : e ≤ᵐ[μ.restrict S] d :=
    (ae_restrict_mem hs).mono fun _ hx => le_of_lt hx
  have eq := (integral_eq_iff_of_ae_le he.integrableOn hd.integrableOn h).mp
    (le_antisymm (integral_mono_ae he.integrableOn hd.integrableOn h) (test S hs))
  filter_upwards [(ae_restrict_iff' hs).mp eq] with s ht
  exact le_of_not_gt fun hlt => hlt.ne (ht hlt)

private theorem restrict_bound {f : ℝ → ℝ} (hf : BoundedOn u v f) (S : Set ℝ) :
    BoundedOn u v (S.indicator f) := by
  obtain ⟨C,hc⟩ := hf
  refine ⟨|C|,fun x hx => ?_⟩
  by_cases hs : x ∈ S
  · simpa [hs] using (hc x hx).trans (le_abs_self C)
  · simp [hs,abs_nonneg]

private theorem prod_integrable {f : ℝ → ℝ} (mf : Measurable f)
    (bf : BoundedOn u v f) (hg : IntegrableOn g (Icc u v)) :
    IntegrableOn (fun x => f x*g x) (Icc u v) := by
  obtain ⟨M,hM⟩ := bf
  apply Integrable.bdd_mul (c := M) hg mf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs]; exact hM x hx

theorem fixed (cost : Cost L D) (hp : Measurable p) (hq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (support : Supports F G L u v p q)
    (mf : Measurable k) (mg : Measurable g)
    (ik : IntegrableOn k (Icc u v)) (ig : IntegrableOn g (Icc u v))
    (fk : Represents u v F k) (gg : Represents u v G g)
    (r : Point) (hr : r ∈ triangle) :
    ∀ᵐ s ∂volume.restrict (Icc u v),
      L (p s,q s) + (k s-s*g s)*(r.1-p s) + g s*(r.2-q s) ≤ L r := by
  let d (s : ℝ) := r.1-p s
  let w (s : ℝ) := r.2-q s-s*d s
  let e (s : ℝ) := L r-L (p s,q s)
  let t (s : ℝ) := d s*k s + w s*g s
  have md : Measurable d := measurable_const.sub hp
  have mw : Measurable w := (measurable_const.sub hq).sub (measurable_id.mul md)
  have me : Measurable e := measurable_const.sub (cost.continuous.measurable.comp (hp.prodMk hq))
  have mt : Measurable t := (md.mul mf).add (mw.mul mg)
  have hd (s : ℝ) (hs : s ∈ Icc u v) : |d s| ≤ 2 := by
    have hx : |r.1| ≤ 1 := (bounds_of_mem hr).1
    have hp' : |p s| ≤ 1 := (bounds_of_mem (base s hs)).1
    unfold d
    linarith [abs_sub r.1 (p s)]
  have bd : BoundedOn u v d := ⟨2,hd⟩
  have bw : BoundedOn u v w := by
    refine ⟨2 + (|u|+|v|)*(2), fun s hs => ?_⟩
    have x : |r.2| ≤ 1 := (bounds_of_mem hr).2
    have y : |q s| ≤ 1 := (bounds_of_mem (base s hs)).2
    have h : |s| ≤ |u|+|v| := abs_le.mpr
      ⟨by linarith [hs.1,neg_le_abs u,abs_nonneg v],by linarith [hs.2,le_abs_self v,abs_nonneg u]⟩
    unfold w
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (by linarith [abs_sub r.2 (q s)])
      (mul_le_mul h (hd s hs) (abs_nonneg _) (by positivity))
  have i₁ := prod_integrable md bd ik
  have i₂ := prod_integrable mw bw ig
  have ie : IntegrableOn e (Icc u v) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top me.aestronglyMeasurable D
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs,abs_le]
    unfold e
    exact ⟨by linarith [cost.oscillation _ (base s hs) r hr],cost.oscillation r hr _ (base s hs)⟩
  have result : ∀ᵐ s ∂volume.restrict (Icc u v), t s ≤ e s := by
    apply le_ae mt me (Integrable.add i₁ i₂) ie
    intro S hS
    have eq (s : ℝ) (hs : s ∈ S) :
        (p s+S.indicator d s,q s+s*S.indicator d s+S.indicator w s) = r := by
      simp only [indicator_of_mem hs,d,w]
      ext <;> dsimp <;> ring
    have ok (s : ℝ) (hs : s ∈ Icc u v) :
        (p s+S.indicator d s,q s+s*S.indicator d s+S.indicator w s) ∈ triangle := by
      by_cases hm : s ∈ S
      · rw [eq s hm]; exact hr
      · simpa [hm] using base s hs
    have a₀ := support _ _ (md.indicator hS) (mw.indicator hS) ok
    rw [fk _ (md.indicator hS) (restrict_bound bd S),
      gg _ (mw.indicator hS) (restrict_bound bw S)] at a₀
    have e₁ : (fun s => S.indicator d s * k s) = S.indicator (fun s => d s*k s) := by
      funext s; by_cases h : s ∈ S <;> simp [h]
    have e₂ : (fun s => S.indicator w s * g s) = S.indicator (fun s => w s*g s) := by
      funext s; by_cases h : s ∈ S <;> simp [h]
    have e₃ : (fun s => L (p s + S.indicator d s, q s + s * S.indicator d s + S.indicator w s)
        - L (p s,q s)) = S.indicator e := by
      funext s
      by_cases h : s ∈ S
      · rw [eq s h,indicator_of_mem h]
      · simp [h]
    rw [e₁,e₂,e₃,integral_indicator hS,integral_indicator hS,integral_indicator hS] at a₀
    unfold t
    rw [integral_add (Integrable.integrableOn i₁) (Integrable.integrableOn i₂)]
    exact a₀
  filter_upwards [result] with s hs
  unfold t e w d at hs
  linarith

theorem valid_ae (cost : Cost L D) (hp : Measurable p) (hq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (line : ∀ s ∈ Icc u v, s*p s-q s = h s)
    (support : Supports F G L u v p q)
    (mf : Measurable k) (mg : Measurable g)
    (ik : IntegrableOn k (Icc u v)) (ig : IntegrableOn g (Icc u v))
    (fk : Represents u v F k) (gg : Represents u v G g) :
    ∀ᵐ s ∂volume.restrict (Icc u v), Valid h k L triangle (s,p s,g s) := by
  obtain ⟨S,count,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset triangle
  have H : ∀ᵐ s ∂volume.restrict (Icc u v), ∀ r ∈ S,
      L (p s,q s) + (k s-s*g s)*(r.1-p s) + g s*(r.2-q s) ≤ L r :=
    (ae_ball_iff count).mpr fun r hr =>
      fixed cost hp hq base support mf mg ik ig fk gg r (sub hr)
  filter_upwards [H,ae_restrict_mem measurableSet_Icc] with s hs hi
  have sl : AngularSupport.slope h (s,p s,g s) = (p s,q s) := by
    unfold AngularSupport.slope
    dsimp
    rw [← line s hi,sub_sub_cancel]
  refine ⟨sl.symm ▸ base s hi,?_⟩
  have cp : Continuous (plane h k L (s,p s,g s)) := by unfold plane; fun_prop
  have sub' : S ⊆ {r | plane h k L (s,p s,g s) r ≤ L r} := by
    intro r hr
    change plane h k L (s,p s,g s) r ≤ L r
    unfold plane
    rw [sl]
    exact hs r hr
  exact fun _ hr => closure_minimal sub' (isClosed_le cp cost.continuous) (dense hr)

end
end DiamondDimerizationEntropy.PointwiseSupport
