module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReserveIntegral.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReserveMix
import Mathlib.Tactic.Module

/-!
An energy comparison for a finite family of strict competitors.
Only the target energy and one measurable upper bound per competitor
need to be integrated. The correcting index may be chosen pointwise.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.ReserveIntegral
open Set MeasureTheory AngularDomination
noncomputable section

abbrev Point := ℝ × ℝ

variable {ι X : Type*} [Fintype ι] {L : Point → ℝ} {D : ℝ}

def change (L : Point → ℝ) (W : X → ℝ) (x d : X → Point) (s : X) :=
  W s * (L (x s+d s)-L (x s))

def minimizes [MeasurableSpace X] (μ : Measure X) (L : Point → ℝ)
    (W : X → ℝ) (x : X → Point) (V : Submodule ℝ (X → Point)) :=
  ∀ d ∈ V, (∀ᵐ s ∂μ, x s+d s ∈ AngularCorner.triangle) →
    Integrable (change L W x d) μ ∧ 0 ≤ ∫ s, change L W x d s ∂μ

theorem point {x y d : Point} {z : ι → Point} {w : ι → ℝ}
    {α β W : ℝ} {budget : ι → ℝ}
    (cost : Cost L D) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hx : x ∈ AngularCorner.triangle) (hy : y ∈ AngularCorner.triangle)
    (hα : 0 < α) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hα' : α*(1 + ∑ i, w i) ≤ 1)
    (hz : ∀ i, x + z i ∈ AngularCorner.triangle)
    (active : ι → Prop) [DecidablePred active]
    (hb : ∀ i, W*(L (x+z i)-L x+(if active i then D else 0)) ≤ budget i)
    (hr : d - β • (y-x) = 0 ∨ ∃ i, active i ∧ 0 < w i ∧
      x + z i + (w i)⁻¹ • (d - β • (y-x)) ∈ AngularCorner.triangle) :
    let h := α • (d + ∑ i, w i • z i)
    x+h ∈ AngularCorner.triangle ∧ W*(L (x+h)-L x) ≤
      α * (W*β*(L y-L x) + ∑ i, w i*budget i) := by
  intro h
  let r := d-β • (y-x)
  have repair : α • r = 0 ∨ ∃ i, active i ∧ 0 < α*w i ∧
      x + z i + (α*w i)⁻¹ • (α • r) ∈ AngularCorner.triangle := by
    rcases hr with hr | ⟨i,hi,hw',hf⟩
    · exact .inl (by rw [show r = 0 from hr,smul_zero])
    · refine .inr ⟨i,hi,mul_pos hα hw',?_⟩
      rw [smul_smul,show (α*w i)⁻¹*α = (w i)⁻¹ by field_simp]
      exact hf
  have mass : α*β + ∑ i, α*w i ≤ 1 := by
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hβ' hα.le]
  have H := ReserveMix.mix (w := fun i => α*w i) (z := fun i => x+z i)
    cost hD hx hy (mul_nonneg hα.le hβ) (fun i => mul_nonneg hα.le (hw i))
    mass hz active repair
  dsimp only at H
  have eq : x + (α*β) • (y-x) + (∑ i, (α*w i) • (x+z i-x)) + α • r = x+h := by
    have e : ∑ i, (α*w i) • (x+z i-x) = α • ∑ i, w i • z i := by
      simp only [Finset.smul_sum,smul_smul,add_sub_cancel_left]
    rw [e]
    unfold r h
    module
  rw [eq] at H
  refine ⟨H.1,(mul_le_mul_of_nonneg_left H.2 hW).trans ?_⟩
  rw [mul_add,mul_add α,Finset.mul_sum,Finset.mul_sum]
  apply add_le_add (le_of_eq (by ring))
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (hb i) (mul_nonneg hα.le (hw i))]

variable [MeasurableSpace X] {μ : Measure X} {W β : X → ℝ}
  {x y d : X → Point} {V : Submodule ℝ (X → Point)}
  {z : ι → X → Point} {w : ι → ℝ} {budget : ι → X → ℝ}

theorem comparison (cost : Cost L D) (hD : 0 ≤ D)
    (opt : minimizes μ L W x V)
    (hd : d ∈ V) (hz : ∀ i, z i ∈ V)
    (hw : ∀ i, 0 ≤ w i) (active : ι → X → Prop) [∀ i, DecidablePred (active i)]
    (hs : ∀ᵐ s ∂μ,
      0 ≤ W s ∧ x s ∈ AngularCorner.triangle ∧ y s ∈ AngularCorner.triangle ∧ 0 ≤ β s ∧ β s ≤ 1 ∧
      (∀ i, x s + z i s ∈ AngularCorner.triangle) ∧
      (∀ i, W s * (L (x s+z i s)-L (x s)+(if active i s then D else 0)) ≤ budget i s) ∧
      (d s - β s • (y s-x s) = 0 ∨ ∃ i, active i s ∧ 0 < w i ∧
        x s + z i s + (w i)⁻¹ • (d s - β s • (y s-x s)) ∈ AngularCorner.triangle))
    (ie : Integrable (fun s => W s*β s*(L (y s)-L (x s))) μ)
    (ib : ∀ i, Integrable (budget i) μ) :
    0 ≤ (∫ s, W s*β s*(L (y s)-L (x s)) ∂μ) + ∑ i, w i*(∫ s, budget i s ∂μ) := by
  have hm := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)
  let α : ℝ := 1/(1 + ∑ i, w i)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α * (1 + ∑ i, w i) ≤ 1 := (div_mul_cancel₀ _ (by positivity)).le
  let δ := α • (d + ∑ i, w i • z i)
  have adm : δ ∈ V := V.smul_mem α (V.add_mem hd
    (V.sum_mem fun i _ => V.smul_mem (w i) (hz i)))
  let A (s : X) := W s*β s*(L (y s)-L (x s))
  let B (s : X) := ∑ i, w i*budget i s
  have H : ∀ᵐ s ∂μ, x s+δ s ∈ AngularCorner.triangle ∧ change L W x δ s ≤ α*(A s+B s) := by
    filter_upwards [hs] with s h
    obtain ⟨hW,hx,hy,hβ,hβ',zh,hb,hr⟩ := h
    have e : δ s = α • (d s + ∑ i, w i • z i s) := by
      simp only [δ,Pi.smul_apply,Pi.add_apply,Finset.sum_apply]
    unfold change
    rw [e]
    exact point cost hD hW hx hy hα hβ hβ' hw hα' zh (fun i => active i s) hb hr
  obtain ⟨iδ,hδ⟩ := opt _ adm (H.mono fun _ h => h.1)
  have hbi (i : ι) (_ : i ∈ Finset.univ) := (ib i).const_mul (w i)
  have bi : Integrable B μ := integrable_finsetSum _ hbi
  have hi : Integrable A μ := ie
  have le := hδ.trans (integral_mono_ae iδ ((hi.add bi).const_mul α)
    (H.mono fun s h => h.2))
  simp only [integral_const_mul,Pi.add_apply] at le
  rw [integral_add hi bi] at le
  unfold B at le
  rw [integral_finsetSum _ hbi] at le
  simp only [integral_const_mul] at le
  exact nonneg_of_mul_nonneg_right le hα

end
end DiamondDimerizationEntropy.ReserveIntegral
