module

/- Adapted from ice-residual-entropy/lean/IceEntropy/WeakEnergy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AffineMinorant
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
Lower semicontinuity for weak convergence tested against integrable
functions. The weight may be any nonnegative integrable function.
Compact induction patches the affine minorants with measurable tests,
including when there are no finite supports at a boundary point.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.WeakEnergy
open MeasureTheory Filter Topology Set
noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure X}
  {f : ℕ → X → E} {g : X → E} {S : Set E} {L : E → ℝ} {φ : X → ℝ} {η : ℝ}

def Weak (μ : Measure X) (f : ℕ → X → E) (g : X → E) : Prop :=
  ∀ (l : E →L[ℝ] ℝ) (φ : X → ℝ), Integrable φ μ →
    Tendsto (fun n => ∫ x, φ x * l (f n x) ∂μ) atTop (𝓝 (∫ x, φ x * l (g x) ∂μ))

def value (μ : Measure X) (L : E → ℝ) (g : X → E) (φ : X → ℝ) :=
  ∫ x, φ x * L (g x) ∂μ

omit [NormedSpace ℝ E] in
theorem integrable (hs : IsCompact S) (cl : Continuous L)
    (mg : Measurable g) (hg : ∀ᵐ x ∂μ, g x ∈ S) (i : Integrable φ μ) :
    Integrable (fun x => φ x * L (g x)) μ := by
  obtain ⟨B,h⟩ := hs.exists_bound_of_continuousOn cl.continuousOn
  exact i.mul_bdd (cl.measurable.comp mg).aestronglyMeasurable
    (hg.mono fun x hx => h _ hx)

omit [NormedSpace ℝ E] in
theorem split (hs : IsCompact S) (cl : Continuous L)
    (mg : Measurable g) (hg : ∀ᵐ x ∂μ, g x ∈ S) (i : Integrable φ μ)
    {A : Set X} (ma : MeasurableSet A) :
    value μ L g (A.indicator φ) + value μ L g (Aᶜ.indicator φ) = value μ L g φ := by
  unfold value
  rw [← integral_add (integrable hs cl mg hg (i.indicator ma))
    (integrable hs cl mg hg (i.indicator ma.compl))]
  simp only [← add_mul,indicator_self_add_compl_apply]

def Good (μ : Measure X) (L : E → ℝ) (f : ℕ → X → E) (g : X → E) (η : ℝ)
    (A : Set E) : Prop :=
  ∀ φ : X → ℝ, Integrable φ μ → (∀ᵐ x ∂μ, 0 ≤ φ x) →
    (∀ᵐ x ∂μ, φ x ≠ 0 → g x ∈ A) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      value μ L g φ ≤ value μ L (f n) φ + η*(∫ x, φ x ∂μ) + δ

omit [NormedSpace ℝ E] in
theorem patch (hs : IsCompact S) (cl : Continuous L) (mg : Measurable g)
    (hg : ∀ᵐ x ∂μ, g x ∈ S) (mf : ∀ n, Measurable (f n))
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S)
    {A B : Set E} (ma : MeasurableSet A)
    (ha : Good μ L f g η A) (hb : Good μ L f g η B) :
    Good μ L f g η (A ∪ B) := by
  classical
  intro w iw hw onAB δ hd
  let T := g ⁻¹' A
  have mt : MeasurableSet T := mg ma
  have a := ha (T.indicator w) (iw.indicator mt) (by
    filter_upwards [hw] with x hx
    rw [indicator_apply]; split <;> simp [hx]) (by
    filter_upwards with x hx
    exact (show x ∈ T from mem_of_indicator_ne_zero hx)) _ (half_pos hd)
  have b := hb (Tᶜ.indicator w) (iw.indicator mt.compl) (by
    filter_upwards [hw] with x hx
    rw [indicator_apply]; split <;> simp [hx]) (by
    filter_upwards [onAB] with x he hx
    have ht : x ∈ Tᶜ := mem_of_indicator_ne_zero hx
    rw [indicator_of_mem ht] at hx
    exact (he hx).resolve_left ht) _ (half_pos hd)
  have e : (∫ x, T.indicator w x ∂μ)+(∫ x, Tᶜ.indicator w x ∂μ) = ∫ x, w x ∂μ := by
    rw [← integral_add (iw.indicator mt) (iw.indicator mt.compl)]
    simp only [indicator_self_add_compl_apply]
  filter_upwards [a,b] with n hn hn'
  rw [← split hs cl mg hg iw mt,← split hs cl (mf n) (hf n) iw mt,← e]
  linarith only [hn,hn']

theorem minorant (hs : IsCompact S) (cl : Continuous L) (mg : Measurable g)
    (hg : ∀ᵐ x ∂μ, g x ∈ S) (mf : ∀ n, Measurable (f n))
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S) (wk : Weak μ f g)
    (l : E →L[ℝ] ℝ) (c η : ℝ) (hl : ∀ y ∈ S, l y+c ≤ L y) :
    Good μ L f g η {y | L y < l y+c+η} := by
  intro w iw hw hit δ hd
  have upper : value μ L g w ≤ (∫ x, w x * l (g x) ∂μ) + (∫ x, w x ∂μ)*(c+η) := by
    rw [← integral_mul_const,← integral_add
      (integrable hs l.continuous mg hg iw) (iw.mul_const _)]
    apply integral_mono_ae (integrable hs cl mg hg iw)
      ((integrable hs l.continuous mg hg iw).add (iw.mul_const _))
    filter_upwards [hw,hit] with x hx hy
    by_cases he : w x = 0
    · simp [he]
    have hz : L (g x) < l (g x)+c+η := hy he
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left hz.le hx]
  filter_upwards [(wk l w iw).eventually_const_lt (sub_lt_self _ hd)] with n hn
  have lower : (∫ x, w x * l (f n x) ∂μ)+(∫ x, w x ∂μ)*c ≤ value μ L (f n) w := by
    rw [← integral_mul_const,← integral_add
      (integrable hs l.continuous (mf n) (hf n) iw) (iw.mul_const _)]
    apply integral_mono_ae
      ((integrable hs l.continuous (mf n) (hf n) iw).add (iw.mul_const _))
      (integrable hs cl (mf n) (hf n) iw)
    filter_upwards [hw,hf n] with x hx hy
    simp only [Pi.add_apply]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hl _ hy) hx
  linarith only [upper,lower,hn]

theorem good (hs : IsCompact S) (cl : Continuous L) (cv : ConvexOn ℝ S L)
    (mg : Measurable g) (hg : ∀ᵐ x ∂μ, g x ∈ S) (mf : ∀ n, Measurable (f n))
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S) (wk : Weak μ f g) (he : 0 < η) :
    Good μ L f g η S := by
  let P (A : Set E) := ∃ B : Set E, A ⊆ B ∧ IsOpen B ∧ Good μ L f g η B
  have pr : P S := by
    refine hs.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅,Subset.rfl,isOpen_empty,?_⟩
      intro w _ _ ho δ hd
      have e : w =ᵐ[μ] 0 := by
        filter_upwards [ho] with x hx
        exact not_ne_iff.mp (fun he => hx he)
      have z (a : X → E) : value μ L a w = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [e] with x hx
        simp only [hx,Pi.zero_apply,zero_mul]
      filter_upwards with n
      rw [z,z,integral_congr_ae e]
      simpa using hd.le
    · rintro s t h ⟨b,hb,ob,p⟩
      exact ⟨b,h.trans hb,ob,p⟩
    · rintro s t ⟨a,ha,oa,pa⟩ ⟨b,hb,ob,pb⟩
      exact ⟨a ∪ b,union_subset_union ha hb,oa.union ob,
        patch hs cl mg hg mf hf oa.measurableSet pa pb⟩
    · intro x hx
      obtain ⟨l,c,hl,hx'⟩ := AffineMinorant.exists_minorant hs cl.continuousOn cv hx he
      have o := isOpen_lt cl ((l.continuous.add (continuous_const (y := c))).add
        (continuous_const (y := η)))
      exact ⟨_,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hx'),_,Subset.rfl,o,
        minorant hs cl mg hg mf hf wk l c η hl⟩
  obtain ⟨b,hb,_,pb⟩ := pr
  exact fun w i hw h => pb w i hw (h.mono fun _ he hn => hb (he hn))

theorem lower (hs : IsCompact S) (cl : Continuous L) (cv : ConvexOn ℝ S L)
    (mg : Measurable g) (hg : ∀ᵐ x ∂μ, g x ∈ S) (mf : ∀ n, Measurable (f n))
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S) (wk : Weak μ f g)
    (i : Integrable φ μ) (pos : ∀ᵐ x ∂μ, 0 ≤ φ x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, value μ L g φ ≤ value μ L (f n) φ + ε := by
  let a := ∫ x, φ x ∂μ
  have ha : 0 ≤ a := integral_nonneg_of_ae pos
  let η := (ε/2)/(a+1)
  have hp : 0 < η := by unfold η; positivity
  have le : η * a ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (show a ≤ a+1 by linarith) hp.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  filter_upwards [good hs cl cv mg hg mf hf wk hp φ i pos
    (hg.mono fun _ h _ => h) _ (half_pos he)] with n hn
  unfold a at le
  linarith

end
end DiamondDimerizationEntropy.WeakEnergy
