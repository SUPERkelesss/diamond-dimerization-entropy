module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogEnvelope.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogMin
public import DiamondDimerizationEntropy.LogReserve

/-! Lattice envelopes and compact strict competitors in logarithmic coordinates. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogEnvelope
open Set MeasureTheory LogGeometry SlabIntegral LogReserve AngularDomination
noncomputable section

def Safe (δ : ℝ) (U : P → ℝ) : Prop :=
  LocallyLipschitz U ∧ ∃ d : LogGeometry.Field, Measurable d ∧ IsGradient U d ∧
    ∀ x, ∀ e : P, ‖e‖ ≤ δ → d x + e ∈ AngularCorner.triangle

variable {u v R δ : ℝ} {p q : ℝ → ℝ} {U V : P → ℝ}

theorem Safe.min (hU : Safe δ U) (hV : Safe δ V) :
    Safe δ (fun x => min (U x) (V x)) := by
  obtain ⟨lu,d,md,hd,bd⟩ := hU
  obtain ⟨lv,e,me,he,be⟩ := hV
  obtain ⟨hl,hg⟩ := LogMin.minimum lu lv hd he
  refine ⟨hl,_,Measurable.ite (measurableSet_le lu.continuous.measurable
    lv.continuous.measurable) md me,hg,fun x => ?_⟩
  split <;> first | exact bd x | exact be x

theorem Safe.max (hU : Safe δ U) (hV : Safe δ V) :
    Safe δ (fun x => max (U x) (V x)) := by
  obtain ⟨lu,d,md,hd,bd⟩ := hU
  obtain ⟨lv,e,me,he,be⟩ := hV
  obtain ⟨hl,hg⟩ := LogMin.maximum lu lv hd he
  refine ⟨hl,_,Measurable.ite (measurableSet_le lv.continuous.measurable
    lu.continuous.measurable) md me,hg,fun x => ?_⟩
  split <;> first | exact bd x | exact be x

theorem comparison (lU : LocallyLipschitz U) (dU : IsGradient U (base p q))
    (mp : Measurable p) (mq : Measurable q) (hbase : ∀ᵐ x ∂μ, base p q x ∈ AngularCorner.triangle)
    (hV : Safe δ V) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hi : Icc u v ⊆ Icc (-R) R) (hin : ∀ x, band u v 0 x → V x < U x)
    (hout : ∀ x, x ∉ box R 0 → U x ≤ V x) :
    ∃ z, Strict u v R δ p q z := by
  obtain ⟨lV,d,md,hd,bd⟩ := hV
  obtain ⟨hl,hg⟩ := LogMin.minimum lU lV dU hd
  let m := fun x => if U x ≤ V x then base p q x else d x
  let z := m - base p q
  have mb : Measurable (base p q) :=
    (mp.comp measurable_fst).prodMk (mq.comp measurable_fst)
  have mm : Measurable m :=
    Measurable.ite (measurableSet_le lU.continuous.measurable lV.continuous.measurable) mb md
  refine ⟨z,hR,hi,hδ,⟨mm.sub mb,_,?_,hl.sub lU,LogMin.sub hg dU⟩,?_⟩
  · have hb : IsCompact (box R 0) := isCompact_Icc.prod isCompact_Icc
    apply hb.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hb.isClosed
    intro x hx
    by_contra hn
    exact hx (show min (U x) (V x) - U x = 0 by rw [min_eq_left (hout x hn),sub_self])
  · filter_upwards [hbase] with x hx
    have hz : base p q x + z x = m x := add_sub_cancel _ _
    rw [hz]
    refine ⟨?_,?_,?_⟩
    · unfold m
      split
      · exact hx
      · simpa only [add_zero] using bd x 0 (by simpa only [norm_zero] using hδ.le)
    · intro hn
      simp [z,m,hout x hn]
    · intro hb e he
      rw [show m x = d x from ite_eq_right (not_le.mpr (hin x hb))]
      exact bd x e he

end
end DiamondDimerizationEntropy.LogEnvelope
