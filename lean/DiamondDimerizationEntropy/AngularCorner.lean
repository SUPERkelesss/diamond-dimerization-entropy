module

public import DiamondDimerizationEntropy.AngularCompletion
import all DiamondDimerizationEntropy.AngularSupport
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The homogeneous blow-up for dimers

For s=x/z we put t=s+1 and replace j by r=p+j. The usable slopes
then satisfy 0 ≤ p ≤ r ≤ 1. This change makes the only possible
nontrivial affine chord horizontal, with t strictly positive.
The local bounded supports come from the variational calculation
in Appendix B. The argument below starts with these supports.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularCorner
open AngularSupport AngularCompletion Set MeasureTheory
noncomputable section

def triangle : Set Point := {x | 0 ≤ x.1 ∧ x.1+x.2 ≤ 1 ∧ x.1-x.2 ≤ 1}
def upper : Set Point := {x | 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ 1}

def undo (x : Point) : Point := (x.1, x.2-x.1)

theorem undo_mem (x : Point) (hx : x ∈ upper) : undo x ∈ triangle := by
  rcases hx with ⟨a,b,c⟩
  exact ⟨a, by change x.1 + (x.2 - x.1) ≤ 1; linarith,
    by change x.1 - (x.2 - x.1) ≤ 1; linarith⟩

theorem upper_closed : IsClosed upper :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

theorem upper_mid : Midpoints upper := by
  rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
  change 0 ≤ (x.1+y.1)/2 ∧ (x.1+y.1)/2 ≤ (x.2+y.2)/2 ∧ (x.2+y.2)/2 ≤ 1
  constructor
  · linarith
  · constructor <;> linarith

/-- The two possible exceptions to strictness on the full slope triangle. -/
def StrictOffSides (F : Point → ℝ) : Prop :=
  ∀ x ∈ triangle, ∀ y ∈ triangle, x.1 ≠ y.1 →
    ¬(x.1+x.2 = 1 ∧ y.1+y.2 = 1) →
    ¬(x.1-x.2 = 1 ∧ y.1-y.2 = 1) →
    F ((x.1+y.1)/2,(x.2+y.2)/2) < (F x + F y)/2

variable {F : Point → ℝ} {h K : ℝ → ℝ} {u v : ℝ}

theorem upper_strict (hf : StrictOffSides F) (hu : 0 < u) :
    Strict (F ∘ undo) upper u v := by
  intro x hx y hy hn alt
  have hne : x.2 ≠ y.2 := alt.resolve_right (fun hz => (not_lt.mpr hz.1) hu)
  have h₁ : ¬((undo x).1+(undo x).2 = 1 ∧ (undo y).1+(undo y).2 = 1) := by
    rintro ⟨a,b⟩
    simp only [undo] at a b
    exact hne (by linarith)
  have h₂ : ¬((undo x).1-(undo x).2 = 1 ∧ (undo y).1-(undo y).2 = 1) := by
    rintro ⟨a,b⟩
    simp only [undo] at a b
    exact hn (by linarith [hx.2.1,hx.2.2,hy.2.1,hy.2.2])
  have he := hf (undo x) (undo_mem x hx) (undo y) (undo_mem y hy) hn h₁ h₂
  simp only [Function.comp_apply,undo] at he ⊢
  rw [show (x.2+y.2)/2-(x.1+y.1)/2 = (x.2-x.1+(y.2-y.1))/2 by ring]
  exact he

theorem shift_support {t : ℝ} {w : Point} (ht : h (t-1) ≤ min (t-1) 0)
    (hv : Valid h K F triangle (t-1,w)) :
    Valid (fun t => h (t-1)) (fun t => K (t-1)) (F ∘ undo) upper (t,w) := by
  have hF := hv.1
  change 0 ≤ w.1 ∧ w.1 + ((t-1)*w.1-h (t-1)) ≤ 1 ∧ w.1 - ((t-1)*w.1-h (t-1)) ≤ 1 at hF
  have hp : w.1 ≤ 1 := by linarith [hF.2.1,hF.2.2]
  constructor
  · change 0 ≤ w.1 ∧ w.1 ≤ t*w.1-h (t-1) ∧ t*w.1-h (t-1) ≤ 1
    refine ⟨hF.1,?_,by linarith [hF.2.1]⟩
    rcases le_total 0 (t-1) with h₀|h₀
    · linarith [mul_nonneg h₀ hF.1, (le_min_iff.mp ht).2]
    · linarith [mul_le_mul_of_nonpos_left hp h₀, (le_min_iff.mp ht).1]
  · intro y hy
    have ha := hv.2 (undo y) (undo_mem y hy)
    simp only [plane,slope,Function.comp_apply,undo] at ha ⊢
    rw [show t*w.1-h (t-1)-w.1 = (t-1)*w.1-h (t-1) by ring]
    linarith only [ha]

/-- Supports are expressed in original (p,j) coordinates. The interval
is parameterized by t=s+1, including for the two primitives. -/
def LocalSupports (h : ℝ → ℝ) (F : Point → ℝ) (u v : ℝ) : Prop :=
  ∃ (K : ℝ → ℝ) (S : Set ℝ) (f : ℝ → Point) (M : ℝ),
    Continuous K ∧ S ⊆ Icc u v ∧ Icc u v ⊆ closure S ∧
    (∀ᵐ x ∂volume, x ∈ Icc u v → x ∈ S) ∧
    (∀ x ∈ S, f x ∈ Icc (-M,-M) (M,M)) ∧
    (∀ x ∈ S, Valid h K F triangle (x-1,f x)) ∧
    IntervalIntegrable (fun x => (f x).2) volume u v ∧
    (∀ a ∈ Icc u v, ∀ b ∈ Icc u v, h (b-1) - h (a-1) = ∫ x in a..b, (f x).1) ∧
    (∀ a ∈ Icc u v, ∀ b ∈ Icc u v, K (b-1) - K (a-1) = ∫ x in a..b, (f x).2)

theorem affine_of_support (ch : Continuous h) (cf : Continuous F) (hf : StrictOffSides F)
    (hb : ∀ s, h s ≤ min s 0) (hu : 0 < u) (hv : u < v)
    (data : LocalSupports h F u v) :
    ∃ p r : ℝ, ∀ t ∈ Icc u v, h (t-1) = t*p - r := by
  obtain ⟨K,S,f,M,ck,hs,hd,hfull,hbound,valid,ig,ph,pk⟩ := data
  have co : Continuous undo := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  apply affine hv.le
  exact angular hv (ch.comp (continuous_id.sub continuous_const))
    (ck.comp (continuous_id.sub continuous_const)) (cf.comp co) upper_closed upper_mid
    (upper_strict hf hu) hs hd hfull f hbound
    (fun x hx => shift_support (hb _) (valid x hx)) ig ph pk

/-- The only possible profile of a homogeneous corner given the
characteristic bound, monotonicity and the local variational supports. -/
theorem fan_of_support (ch : Continuous h) (cf : Continuous F) (hf : StrictOffSides F)
    (hb : ∀ s, h s ≤ min s 0) (hm : Monotone h)
    (hl : ∀ s ≤ -1, h s = s)
    (charts : ∀ u v : ℝ, 0 < u → u < v → -1 < h (u-1) → LocalSupports h F u v)
    (s : ℝ) : h s = min s (-1) := by
  rcases le_or_gt s (-1) with hs|hs
  · rw [min_eq_left hs, hl s hs]
  rw [min_eq_right hs.le]
  have h₀ := hl (-1) le_rfl
  have h₁ := hm hs.le
  refine le_antisymm ?_ (by linarith)
  by_contra! hh
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hs.le ch.continuousOn
    (show (h s-1)/2 ∈ Icc (h (-1)) (h s) from ⟨by linarith,by linarith⟩)
  have haa : -1 < a := lt_of_le_of_ne ha.1 fun e => by rw [← e] at he; linarith
  have has : a < s := lt_of_le_of_ne ha.2 fun e => by rw [e] at he; linarith
  have hd : 0 < h s - h a := by linarith
  let v := s+1 + 2*(s-a)/(h s-h a)
  have hv : s+1 < v := lt_add_of_pos_right _ (div_pos (by linarith) hd)
  have hv' : a+1 < v := by linarith
  have hu : 0 < a+1 := by linarith
  obtain ⟨p,r,hpr⟩ := affine_of_support ch cf hf hb hu hv'
    (charts _ _ hu hv' (by rw [add_sub_cancel_right]; linarith))
  have ea := hpr (a+1) ⟨le_rfl,hv'.le⟩
  have es := hpr (s+1) ⟨by linarith,hv.le⟩
  rw [add_sub_cancel_right] at ea es
  have ed : (s-a)*p = h s - h a := by linarith
  have ee : v*p = (s+1)*p + 2 := by
    unfold v
    rw [add_mul,div_mul_eq_mul_div,mul_assoc,ed,mul_div_cancel_right₀ _ hd.ne']
  have ev := hpr v ⟨hv'.le,le_rfl⟩
  linarith [(le_min_iff.mp (hb (v-1))).2]

end
end DiamondDimerizationEntropy.AngularCorner
