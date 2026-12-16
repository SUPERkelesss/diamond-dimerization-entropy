module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularDomination.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularCorner
public import DiamondDimerizationEntropy.AngularPrimitive
public import DiamondDimerizationEntropy.IntervalDensity
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp

/-!
The segment centred at (0,-h) on the vertical side bounds the dual functional.
The actual gradients may be on any face of the constraint triangle.
We use the linear coordinates F = A + s G and G on one compact interval.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularDomination
open MeasureTheory Set IntervalDensity AngularCorner
noncomputable section

theorem bounds_of_mem {x : ℝ × ℝ} (hx : x ∈ triangle) :
    |x.1| ≤ 1 ∧ |x.2| ≤ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := hx
  constructor <;> rw [abs_le] <;> constructor <;> linarith

structure Cost (L : ℝ × ℝ → ℝ) (D : ℝ) : Prop where
  continuous : Continuous L
  convex : ConvexOn ℝ triangle L
  oscillation : ∀ x ∈ triangle, ∀ y ∈ triangle, L x - L y ≤ D

/-- A change (d, s*d+w) corresponds to the two coordinates d,w.
The slope is represented by (p,q) on the interval. -/
def Supports (F G : Functional) (L : ℝ × ℝ → ℝ) (u v : ℝ)
    (p q : ℝ → ℝ) : Prop :=
  ∀ d w : ℝ → ℝ, Measurable d → Measurable w →
    (∀ s ∈ Icc u v, (p s + d s, q s + s*d s + w s) ∈ triangle) →
    F d + G w ≤ ∫ s in Icc u v, L (p s + d s, q s + s*d s + w s) - L (p s,q s)

variable {L : ℝ × ℝ → ℝ} {C D δ u v : ℝ} {p q h : ℝ → ℝ} {F G : Functional}

theorem move (cost : Cost L D) {s x y X Y w : ℝ}
    (base : (x,y) ∈ triangle) (margin : 0 < δ)
    (hx : |X| ≤ 1) (hy : ∀ r : ℝ, |r| ≤ δ → (X,Y+r) ∈ triangle) (line : Y-y = s*(X-x)) (hw : |w| ≤ δ) :
    let θ := |w|/δ
    let d := θ*(X-x)
    (x+d, y+s*d+w) ∈ triangle ∧ |d| ≤ (2)*θ ∧
      L (x+d,y+s*d+w) - L (x,y) ≤ D*θ := by
  intro θ d
  have hθ : 0 ≤ θ := div_nonneg (abs_nonneg _) margin.le
  have ht : θ ≤ 1 := (div_le_iff₀ margin).mpr (by simpa)
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, |r| ≤ δ ∧ θ*r = w := by
    rcases le_total 0 w with hp|hn
    · exact ⟨δ,le_of_eq (abs_of_pos margin),by
        unfold θ; rw [abs_of_nonneg hp,div_mul_cancel₀ _ margin.ne']⟩
    · exact ⟨-δ,by rw [abs_neg,abs_of_pos margin],by
        unfold θ; rw [abs_of_nonpos hn,mul_neg,div_mul_cancel₀ _ margin.ne',neg_neg]⟩
  have inside : (X,Y+r) ∈ triangle := hy r hr
  have mix : (x+d,y+s*d+w) = (1-θ) • (x,y) + θ • (X,Y+r) := by
    ext <;> simp only [d,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      smul_eq_mul]
    · ring
    · linear_combination -θ * line - he
  have H := cost.convex.2 base inside (sub_nonneg.mpr ht) hθ (sub_add_cancel 1 θ)
  rw [← mix,smul_eq_mul,smul_eq_mul] at H
  refine ⟨mix.symm ▸ cost.convex.1 base inside (sub_nonneg.mpr ht) hθ (sub_add_cancel 1 θ),
    ?_,?_⟩
  · have hh : |X-x| ≤ 2 := by
      have ha : |x| ≤ 1 := (bounds_of_mem base).1
      linarith [abs_sub X x]
    unfold d
    rw [abs_mul,abs_of_nonneg hθ,mul_comm]
    exact mul_le_mul_of_nonneg_right hh hθ
  · linarith [mul_le_mul_of_nonneg_left (cost.oscillation _ inside _ base) hθ]

theorem bounded_test (hC : 0 ≤ C) (cost : Cost L D)
    (hp : Measurable p) (hq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (HF : Dominated F u v C) (support : Supports F G L u v p q)
    {X Y : ℝ → ℝ} (mx : Measurable X) (margin : 0 < δ)
    (anchor : ∀ s ∈ Icc u v, |X s| ≤ 1 ∧ (∀ r : ℝ, |r| ≤ δ → (X s,Y s+r) ∈ triangle) ∧ Y s-q s = s*(X s-p s))
    (w : ℝ → ℝ) (mw : Measurable w) (hw : ∀ s ∈ Icc u v, |w s| ≤ δ) :
    G w ≤ ((D+2*C)/δ) * ∫ s in Icc u v, |w s| := by
  let θ := fun s => |w s|/δ
  let d := fun s => θ s * (X s-p s)
  let V := fun s => (p s+d s,q s+s*d s+w s)
  let E := fun s => L (V s) - L (p s,q s)
  have mθ : Measurable θ := (continuous_id.abs.measurable.comp mw).div_const δ
  have md : Measurable d := mθ.mul (mx.sub hp)
  have mV : Measurable V := (hp.add md).prodMk ((hq.add (measurable_id.mul md)).add mw)
  have mE : Measurable E :=
    (cost.continuous.measurable.comp mV).sub
      (cost.continuous.measurable.comp (hp.prodMk hq))
  have good (s : ℝ) (hs : s ∈ Icc u v) :
      V s ∈ triangle ∧ |d s| ≤ 2*θ s ∧ E s ≤ D*θ s := by
    obtain ⟨ax,ay,eq⟩ := anchor s hs
    exact move cost (base s hs) margin ax ay eq (hw s hs)
  have db (s : ℝ) (hs : s ∈ Icc u v) : |d s| ≤ 2 := by
    have h1 : θ s ≤ 1 := (div_le_iff₀ margin).mpr (by simpa using hw s hs)
    exact (good s hs).2.1.trans (mul_le_of_le_one_right (by positivity) h1)
  have it : IntegrableOn θ (Icc u v) volume := by
    apply IntegrableOn.of_bound measure_Icc_lt_top mθ.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ θ s by unfold θ; positivity)]
    exact (div_le_iff₀ margin).mpr (by simpa using hw s hs)
  have id' : IntegrableOn d (Icc u v) volume := by
    apply IntegrableOn.of_bound measure_Icc_lt_top md.aestronglyMeasurable (2)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]; exact db s hs
  have ie : IntegrableOn E (Icc u v) volume := by
    apply IntegrableOn.of_bound measure_Icc_lt_top mE.aestronglyMeasurable D
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by unfold E; linarith [cost.oscillation _ (base s hs) _ (good s hs).1],
      cost.oscillation _ (good s hs).1 _ (base s hs)⟩
  have he := setIntegral_mono_on ie (it.const_mul D) measurableSet_Icc
    (fun s hs => (good s hs).2.2)
  have hi := setIntegral_mono_on id'.abs (it.const_mul (2)) measurableSet_Icc
    (fun s hs => (good s hs).2.1)
  rw [integral_const_mul] at he hi
  have hs : F d + G w ≤ ∫ s in Icc u v, E s :=
    support d w md mw (fun s h => (good s h).1)
  have hd := (neg_le_abs _).trans ((HF d md ⟨2,db⟩).trans
    (mul_le_mul_of_nonneg_left hi hC))
  calc
    G w ≤ (D+2*C) * ∫ s in Icc u v, θ s := by linarith
    _ = _ := by unfold θ; rw [integral_div]; ring


theorem dominate (hC : 0 ≤ C) (cost : Cost L D)
    (hp : Measurable p) (hq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (HF : Dominated F u v C) (support : Supports F G L u v p q)
    {X Y : ℝ → ℝ} (mx : Measurable X) (margin : 0 < δ)
    (anchor : ∀ s ∈ Icc u v, |X s| ≤ 1 ∧ (∀ r : ℝ, |r| ≤ δ → (X s,Y s+r) ∈ triangle) ∧ Y s-q s = s*(X s-p s)) :
    Dominated G u v ((D+2*C)/δ) := by
  intro w mw bw
  obtain ⟨M,hM⟩ := bw
  let c := δ / (|M|+1)
  have hc : 0 < c := by unfold c; positivity
  have m : Measurable (c • w) := measurable_const.mul mw
  have small (s) (hs : s ∈ Icc u v) : |(c • w) s| ≤ δ := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((hM s hs).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) hc.le)
    exact le_of_eq (div_mul_cancel₀ _ (by positivity : |M|+1 ≠ 0))
  have test := bounded_test hC cost hp hq base HF support mx margin anchor
  have h₁ := test _ m small
  have h₂ := test _ m.neg (fun s hs => by rw [Pi.neg_apply,abs_neg]; exact small s hs)
  simp only [map_neg,map_smul,smul_eq_mul,Pi.neg_apply,abs_neg,
    Pi.smul_apply,abs_mul,abs_of_pos hc,integral_const_mul] at h₁ h₂
  rw [abs_le]
  exact ⟨le_of_mul_le_mul_left (by linarith) hc, le_of_mul_le_mul_left (by linarith) hc⟩

/-- The zero-mean variation identity and a sup norm bound suffice. No
dual density on either component is hypothesized. -/
theorem both (huv : u < v) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (cost : Cost L D)
    (inside : ∀ s ∈ Icc u v, -1 < h s ∧ h s ≤ 0) (ch : Continuous h)
    (hp : Measurable p) (hq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (line : ∀ s ∈ Icc u v, s*p s - q s = h s)
    (support : Supports F G L u v p q)
    (identity : ∀ f, Measurable f → AngularPrimitive.BoundedOn u v f →
      (∫ x in Icc u v, f x) = 0 → F f = -G (AngularPrimitive.primitive u f))
    (bound : ∀ g, Measurable g → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ Icc u v, |g x| ≤ M) → |G g| ≤ C * M) :
    ∃ E D' : ℝ, 0 ≤ E ∧ 0 ≤ D' ∧ Dominated F u v E ∧ Dominated G u v D' := by
  obtain ⟨E,hE,hF⟩ := AngularPrimitive.exists_bound huv hC identity bound
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) ch.continuousOn
  let δ := 1+h a
  have hδ : 0 < δ := by unfold δ; linarith [(inside a ha).1]
  refine ⟨E,(D+2*E)/δ,hE,by positivity,hF,?_⟩
  refine dominate hE cost hp hq base hF support (X := fun _ => 0) measurable_const hδ
    (Y := fun s => -h s) ?_
  intro s hs
  refine ⟨by norm_num,?_,by linarith [line s hs]⟩
  intro r hr
  have le : h a ≤ h s := hm hs
  have hr' := abs_le.mp hr
  unfold δ at hr'
  change 0 ≤ (0 : ℝ) ∧ 0 + (-h s + r) ≤ 1 ∧ 0 - (-h s + r) ≤ 1
  exact ⟨le_rfl,by linarith,by linarith [(inside s hs).2]⟩

end
end DiamondDimerizationEntropy.AngularDomination
