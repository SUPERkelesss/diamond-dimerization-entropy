module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogReserve.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogTranslate
public import DiamondDimerizationEntropy.ReserveIntegral

/-! A strict competitor on one angular rectangle supplies the reserves
on every logarithmic scale. Costs are allowed to change on its full
support, including outside the tested angular sector. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogReserve
open Set MeasureTheory Real LogGeometry SlabIntegral LogTranslate AngularDomination
noncomputable section

def band (u v k : ℝ) (x : P) : Prop :=
  x.1 ∈ Icc u v ∧ k ≤ x.2 ∧ x.2 ≤ k+1

def box (R k : ℝ) := Icc (-R) R ×ˢ Icc (k-R) (k+R)

structure Strict (u v R δ : ℝ) (p q : ℝ → ℝ) (z : LogGeometry.Field) : Prop where
  size : 1 ≤ R
  horizontal : Icc u v ⊆ Icc (-R) R
  pos : 0 < δ
  test : z ∈ compactTests
  field : ∀ᵐ x ∂μ, base p q x + z x ∈ AngularCorner.triangle ∧
    (x ∉ box R 0 → z x = 0) ∧
    (band u v 0 x → ∀ e : P, ‖e‖ ≤ δ → base p q x + z x + e ∈ AngularCorner.triangle)

variable {D R u v δ : ℝ} {p q : ℝ → ℝ} {z : LogGeometry.Field} {L : P → ℝ}

theorem transfer (hs : Strict u v R δ p q z) (k : ℝ) :
    ∀ᵐ x ∂μ, base p q x + z (shift k x) ∈ AngularCorner.triangle ∧
      (x ∉ box R k → z (shift k x) = 0) ∧
      (band u v k x → ∀ e : P, ‖e‖ ≤ δ → base p q x + z (shift k x) + e ∈ AngularCorner.triangle) := by
  filter_upwards [ae_shift k hs.field] with x h
  refine ⟨h.1,fun hn => h.2.1 (fun hf => hn ⟨hf.1,?_⟩),fun hb => h.2.2 ⟨hb.1,?_⟩⟩
  · have e : x.2-k ∈ Icc (0-R) (0+R) := hf.2
    exact ⟨by linarith [e.1],by linarith [e.2]⟩
  · change 0 ≤ x.2 - k ∧ x.2 - k ≤ 0+1
    constructor <;> linarith [hb.2.1,hb.2.2]

theorem allowance (hs : Strict u v R δ p q z)
    (cost : Cost L D) (hD : 0 ≤ D) (k : ℝ) (x : P)
    [Decidable (band u v k x)] (hx : base p q x ∈ AngularCorner.triangle)
    (hz : base p q x + z (shift k x) ∈ AngularCorner.triangle)
    (ho : x ∉ box R k → z (shift k x) = 0) :
    weight x * (L (base p q x + z (shift k x)) - L (base p q x) +
      (if band u v k x then D else 0)) ≤ reserveCost R D k x := by
  have hr := hs.size
  change _ ≤ (box R k).indicator (fun x => 2*D*exp (2*x.2)) x
  by_cases hb : x ∈ box R k
  · rw [indicator_of_mem hb]
    have inc := cost.oscillation _ hz _ hx
    have add : (if band u v k x then D else 0) ≤ D := by split; exact le_rfl; exact hD
    rw [mul_comm (2*D)]
    unfold weight
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith
  · have hn : ¬band u v k x := by
      rintro ⟨hi,hlo,hhi⟩
      exact hb ⟨hs.horizontal hi,by linarith,by linarith⟩
    rw [indicator_of_notMem hb,ho hb,ite_eq_right hn]
    simp

end
end DiamondDimerizationEntropy.LogReserve
