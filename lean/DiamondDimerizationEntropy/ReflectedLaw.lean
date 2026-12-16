module

public import DiamondDimerizationEntropy.Reflection
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Conditional reflection in a double prism

The observation o can be infinite. Masks and the selected outer events
are finite. The probability of two occurrences of e conditional on
o and x comes from independent samples with the same one-sided kernel.
The Gibbs assumption equates probabilities of individual legal
fillings on each measurable exterior test. No ratios of branch
probabilities and no support assumption on the masks are used.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.ReflectedLaw
open MeasureTheory Set Finset
open scoped Classical
noncomputable section

variable {Ω O E X A : Type*} [MeasurableSpace Ω] [MeasurableSpace O]

/-- Ω carries the two-sided chain. O is the rest of its middle plane.
E can index just the good exterior patterns, so the simultaneous
events are not required to exhaust the probability space. -/
structure Readout (Ω O E X A : Type*) where
  outside : Ω → O
  mask : Ω → X
  both : E → Set Ω
  pair : Ω → A × A

variable {ν : Measure Ω} {μ : Measure O}
variable {p : O → X → ℝ} {k : O → E → X → ℝ}
variable {C : E → X → Finset A} {r : Readout Ω O E X A}

def event (r : Readout Ω O E X A) (S : Set O) (e : E) (x : X) :=
  {ω | r.outside ω ∈ S ∧ r.mask ω = x ∧ ω ∈ r.both e}

def atom (r : Readout Ω O E X A) (S : Set O) (e : E) (x : X) (a : A × A) :=
  {ω ∈ event r S e x | r.pair ω = a}

def pairs (C : E → X → Finset A) (e : E) (x : X) :=
  C e x ×ˢ C e x

def Z (C : E → X → Finset A) (e : E) (x : X) : ℝ := (C e x).card

/-- All probabilistic hypotheses are on observable events. The final
field is the joint disintegration after conditional reflection. -/
structure Coupled (ν : Measure Ω) (μ : Measure O) (r : Readout Ω O E X A)
    (C : E → X → Finset A) (p : O → X → ℝ) (k : O → E → X → ℝ) : Prop where
  legal : ∀ e, ∀ ω ∈ r.both e, r.pair ω ∈ pairs C e (r.mask ω)
  measurable : ∀ S, MeasurableSet S → ∀ e x, ∀ a ∈ pairs C e x,
    MeasurableSet (atom r S e x a)
  gibbs : ∀ S, MeasurableSet S → ∀ e x y, ∀ a ∈ pairs C e x, ∀ b ∈ pairs C e y,
    ν.real (atom r S e x a) = ν.real (atom r S e y b)
  integrable : ∀ e x, Integrable (fun o => p o x * k o e x ^ 2) μ
  joint : ∀ S, MeasurableSet S → ∀ e x,
    ν.real (event r S e x) = ∫ o in S, p o x * k o e x ^ 2 ∂μ

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem count (law : Coupled ν μ r C p k) (S : Set O) (hs : MeasurableSet S) (e : E)
    (x : X) (a : A × A) (ha : a ∈ pairs C e x) (y : X) :
    (∫ o in S, p o y * k o e y ^ 2 ∂μ) = ν.real (atom r S e x a) * Z C e y ^ 2 := by
  have eq : event r S e y = ⋃ b ∈ pairs C e y, atom r S e y b := by
    ext ω
    rw [mem_iUnion₂]
    constructor
    · intro he
      have hok := law.legal e ω he.2.2
      rw [he.2.1] at hok
      exact ⟨r.pair ω,hok,he,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h
  have dis : Set.PairwiseDisjoint (↑(pairs C e y)) (atom r S e y) := by
    intro i _ j _ hne
    exact Set.disjoint_left.mpr fun _ hi hj => hne (hi.2.symm.trans hj.2)
  rw [← law.joint S hs e y,eq,measureReal_biUnion_finset dis (law.measurable S hs e y)]
  calc
    _ = ∑ _b ∈ pairs C e y, ν.real (atom r S e x a) :=
      sum_congr rfl fun b hb => law.gibbs S hs e y x b hb a ha
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,pairs,Z,card_product,Nat.cast_mul]
      ring

/-- Extract a common coefficient for one wall pattern. Both the event
and the set of possible fillings may have zero mass. -/
theorem square_one [Fintype X] (law : Coupled ν μ r C p k)
    (hp : ∀ᵐ o ∂μ, ∀ x, 0 ≤ p o x) (e : E) :
    ∃ c : O → ℝ, (∀ᵐ o ∂μ, 0 ≤ c o) ∧
      ∀ᵐ o ∂μ, ∀ x, p o x * k o e x ^ 2 = c o * Z C e x ^ 2 := by
  by_cases h : ∃ x, (C e x).Nonempty
  · obtain ⟨x,a,ha⟩ := h
    have hin : (a,a) ∈ pairs C e x := mem_product.mpr ⟨ha,ha⟩
    let c := fun o => (p o x * k o e x ^ 2) / (Z C e x ^ 2)
    have pos : 0 < Z C e x := by
      unfold Z
      exact_mod_cast card_pos.mpr (show (C e x).Nonempty from ⟨a,ha⟩)
    refine ⟨c,?_,ae_all_iff.mpr fun y => ?_⟩
    · filter_upwards [hp] with o ho
      exact div_nonneg (mul_nonneg (ho x) (sq_nonneg _)) (sq_nonneg _)
    · apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (law.integrable e y)
        (((law.integrable e x).div_const _).mul_const _)
      intro S hs _
      simp only [integral_mul_const,integral_div]
      rw [count law S hs e x _ hin y,count law S hs e x _ hin x,
        mul_div_cancel_right₀ _ (pow_ne_zero _ pos.ne')]
  · refine ⟨fun _ => 0,.of_forall fun _ => le_rfl,ae_all_iff.mpr fun y => ?_⟩
    have hz : C e y = ∅ := not_nonempty_iff_eq_empty.mp fun he => h ⟨y,he⟩
    have hi : Integrable (fun _ : O => (0:ℝ) * Z C e y ^ 2) μ := integrable_const _
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (law.integrable e y) hi
    intro S hs _
    have he : event r S e y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hw
      have hj := law.legal e ω hw.2.2
      rw [hw.2.1,pairs,hz] at hj
      simp at hj
    rw [← law.joint S hs e y,he]
    simp

theorem square [Fintype X] [Fintype E] (law : Coupled ν μ r C p k)
    (hp : ∀ᵐ o ∂μ, ∀ x, 0 ≤ p o x) :
    ∃ c : O → E → ℝ, (∀ᵐ o ∂μ, ∀ e, 0 ≤ c o e) ∧
      ∀ᵐ o ∂μ, ∀ e x, p o x * k o e x ^ 2 = c o e * Z C e x ^ 2 := by
  choose c hc he using square_one law hp
  exact ⟨fun o e => c e o,ae_all_iff.mpr hc,ae_all_iff.mpr he⟩

theorem moment [Fintype X] [Fintype E] (law : Coupled ν μ r C p k)
    (F : X → ℝ) (d : ℝ)
    (hp : ∀ᵐ o ∂μ, ∀ x, 0 ≤ p o x ∧ p o x ≤ 1) (hf : ∀ x, 0 ≤ F x)
    (hk : ∀ᵐ o ∂μ, (∀ e x, 0 ≤ k o e x) ∧ (∀ x, ∑ e, k o e x ≤ 1))
    (hd : 0 ≤ d)
    (hgood : ∀ e, d * (∑ x, Z C e x) ≤ ∑ x, Z C e x * F x)
    (hb : Integrable (fun o => ∑ x, p o x * (∑ e, k o e x)) μ)
    (ha : Integrable (fun o => ∑ x, p o x * F x ^ 2) μ) :
    (d * ∫ o, ∑ x, p o x * (∑ e, k o e x) ∂μ)^2 ≤
      (Fintype.card X : ℝ) * ∫ o, ∑ x, p o x * F x^2 ∂μ := by
  obtain ⟨c,hc,he⟩ := square law (hp.mono fun _ ho x => (ho x).1)
  exact Reflection.integrated_plane_moment p F k (Z C) c d hp hf hk
    (fun _ _ => Nat.cast_nonneg _) hc hd he hgood hb ha

end
end DiamondDimerizationEntropy.ReflectedLaw
