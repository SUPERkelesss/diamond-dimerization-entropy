module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogFirstVariation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogTarget
public import DiamondDimerizationEntropy.AngularDefect

/-!
The one-dimensional angular estimate from compact local minimality in
two dimensions and a single strict comparison test. The proof needs no
compactness of rescaled dual functionals and no differentiability of the
convex density, even on a side of the triangle.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.LogFirstVariation
open MeasureTheory Set Real LogGeometry LogTarget LogReserve LogTranslate
open SlabPenalty SlabIntegral AngularPenalty AngularDomination
noncomputable section

variable {u v D R δ : ℝ} {L : P → ℝ} {p q : ℝ → ℝ} {z : LogGeometry.Field}

def Minimal (L : P → ℝ) (p q : ℝ → ℝ) : Prop :=
  ReserveIntegral.minimizes μ L weight (base p q) compactTests

theorem estimate (huv : u < v) (hD : 0 ≤ D)
    (cost : Cost L D) (mp : Measurable p) (mq : Measurable q)
    (hx : ∀ s ∈ Icc u v, (p s,q s) ∈ AngularCorner.triangle)
    (hf : ∀ᵐ s : ℝ, (p s,q s) ∈ AngularCorner.triangle)
    (opt : Minimal L p q) (hs : LogReserve.Strict u v R δ p q z) :
    Estimate u v L p q := by
  classical
  have hd := hs.pos
  have hR := zero_le_one.trans hs.size
  obtain ⟨C,hc,h⟩ := LogTarget.error (p := p) (q := q) huv (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨B,hB,bound⟩ := exists_reserve_bound hR hD
  refine ⟨B*C/δ,by positivity,?_⟩
  intro y hy M hm hi hw
  have hy₁ (s : ℝ) (h₁ : s ∈ Icc u v) : |y.1 s| ≤ 2*1 := by
    have hi : |p s+y.1 s| ≤ 1 := (bounds_of_mem (hy.2.2 s h₁)).1
    have hl : |p s| ≤ 1 := (bounds_of_mem (hx s h₁)).1
    have he := abs_sub (p s+y.1 s) (p s)
    rw [add_sub_cancel_left] at he
    linarith
  apply SlabPenalty.limit (by positivity) hm
  intro n
  let w := amount C M δ n
  let Z := fun k : Fin (n+2) => z ∘ shift k.val
  let E := fun k : Fin (n+2) => reserveCost R D k.val
  let act := fun k : Fin (n+2) => band u v k.val
  have hy' := LogTarget.integral n cost mp mq hx hy
  have hw' : ∀ k, 0 ≤ w k := amount_nonneg hc hm hd n
  have hz' (k : Fin (n+2)) : Z k ∈ compactTests := compact_shift _ hs.test
  have hz : ∀ᵐ x ∂μ, ∀ k : Fin (n+2),
      base p q x + Z k x ∈ AngularCorner.triangle ∧
      (x ∉ box R k.val → Z k x = 0) ∧
      (act k x → ∀ e : P, ‖e‖ ≤ δ → base p q x + Z k x + e ∈ AngularCorner.triangle) :=
    ae_all_iff.mpr (fun k => transfer hs k.val)
  have hd' := LogTrial.admitted n huv hy.1 hy₁ (by positivity)
  have hx' : ∀ᵐ x ∂μ, base p q x ∈ AngularCorner.triangle := Measure.quasiMeasurePreserving_fst.ae hf
  have comp := ReserveIntegral.comparison (y := target u v p q y) (β := coef n)
    (budget := E) cost hD opt hd' hz' hw' act (by
      filter_upwards [hx',hz] with x h₀ hk
      refine ⟨(exp_pos _).le,h₀,?_,(coeff n x).1,(coeff n x).2,fun i => (hk i).1,
        fun i => allowance hs cost hD i.val x h₀ (hk i).1 (hk i).2.1,?_⟩
      · unfold target
        split
        · exact hy.2.2 _ ‹_›
        · exact h₀
      · rcases h y hy.1 hy₁ M hm hi hw δ hd n x with he | ⟨k,he,hp,hr⟩
        · exact .inl he
        · exact .inr ⟨k,he,hp,(hk k).2.2 he _ hr⟩)
    hy'.1 (fun k => reserve_integrable R D k.val)
  rw [hy'.2] at comp
  refine comp.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
  apply (mul_le_mul_of_nonneg_left (bound k.val) (hw' k)).trans
  apply le_of_eq
  unfold w amount
  rw [neg_mul,Real.exp_neg]
  field_simp

end
end DiamondDimerizationEntropy.LogFirstVariation
