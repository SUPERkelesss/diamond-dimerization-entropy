module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FunctionalChart.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularRepresentation

/-!
The bounded supporting planes deduced from the two identities of the
first variation.  The functionals supplied here are only norm-bounded
on bounded tests. All the required density, integrability, primitive
and common-full-measure assertions are conclusions.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.FunctionalChart
open MeasureTheory Set AngularDomination IntervalDensity AngularPrimitive
open AngularSupport AngularCorner
noncomputable section

variable {u v D : ℝ} {L : Point → ℝ} {h p q : ℝ → ℝ}

theorem dense {S : Set ℝ} (huv : u < v) (full : ∀ᵐ x ∂volume, x ∈ Icc u v → x ∈ S) :
    Icc u v ⊆ closure S := by
  have d := Measure.dense_of_ae full
  rw [← closure_Ioo huv.ne]
  refine closure_minimal ?_ isClosed_closure
  intro s hs
  apply mem_closure_iff.mpr
  intro o ho hso
  obtain ⟨t,⟨hto,hti⟩,ht⟩ := mem_closure_iff.mp (d s)
    (o ∩ Ioo u v) (ho.inter isOpen_Ioo) ⟨hso,hs⟩
  exact ⟨t,hto,ht (Ioo_subset_Icc_self hti)⟩

structure Variation (u v : ℝ) (L : Point → ℝ) (p q : ℝ → ℝ) where
  F : Functional
  G : Functional
  C : ℝ
  pos : 0 ≤ C
  support : AngularDomination.Supports F G L u v p q
  identity : ∀ f, Measurable f → BoundedOn u v f →
    (∫ x in Icc u v, f x) = 0 → F f = -G (primitive u f)
  bound : ∀ g, Measurable g → ∀ M : ℝ, 0 ≤ M →
    (∀ x ∈ Icc u v, |g x| ≤ M) → |G g| ≤ C * M

theorem supports (huv : u < v) (hD : 0 ≤ D) (cost : Cost L D)
    (ch : Continuous h)
    (inside : ∀ s ∈ Icc (u-1) (v-1), -1 < h s ∧ h s ≤ 0)
    (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc (u-1) (v-1), (p s,q s) ∈ triangle)
    (line : ∀ s ∈ Icc (u-1) (v-1), s*p s-q s = h s)
    (ph : ∀ s ∈ Icc (u-1) (v-1), ∀ t ∈ Icc (u-1) (v-1), h t-h s = ∫ x in s..t, p x)
    (var : Variation (u-1) (v-1) L p q) : LocalSupports h L u v := by
  have hv := sub_lt_sub_right huv 1
  obtain ⟨_,E,_,hE,_,hg⟩ := both hv var.pos hD cost inside ch mp mq
    base line var.support var.identity var.bound
  obtain ⟨k,g,pair⟩ := AngularRepresentation.pair hv hE var.identity hg
  let S := {s ∈ Icc (u-1) (v-1) | |g s| ≤ E ∧ Valid h k L triangle (s,p s,g s)}
  have valid := PointwiseSupport.valid_ae cost mp mq base line var.support
    pair.continuous.measurable pair.measurable (pair.continuous.integrableOn_Icc)
    pair.integrable pair.first pair.second
  have full : ∀ᵐ s ∂volume, s ∈ Icc (u-1) (v-1) → s ∈ S := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [ae_restrict_mem measurableSet_Icc,pair.bounded,valid] with s hs hb' hs'
    exact ⟨hs,hb',hs'⟩
  have mem (s : ℝ) : s - 1 ∈ Icc (u-1) (v-1) ↔ s ∈ Icc u v := by
    simp only [mem_Icc,sub_le_sub_iff_right]
  let T := {t : ℝ | t-1 ∈ S}
  have ht : ∀ᵐ t ∂volume, t ∈ Icc u v → t ∈ T := by
    have hq := (measurePreserving_add_right volume (-1 : ℝ)).quasiMeasurePreserving.ae full
    filter_upwards [hq] with t he ht
    change t-1 ∈ S
    simpa only [sub_eq_add_neg] using he (by simpa only [sub_eq_add_neg] using (mem t).mpr ht)
  refine ⟨k,T,fun x => (p (x-1),g (x-1)),max 1 E,pair.continuous,
    fun t (hT : t-1 ∈ S) => (mem t).mp hT.1,dense huv ht,ht,?_,
    fun _ hx => hx.2.2,?_,?_,?_⟩
  · intro t hx
    have bp := abs_le.mp ((bounds_of_mem (base (t-1) hx.1)).1.trans (le_max_left 1 E))
    have bg := abs_le.mp (hx.2.1.trans (le_max_right 1 E))
    exact ⟨⟨bp.1,bg.1⟩,⟨bp.2,bg.2⟩⟩
  · have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hv.le).mpr pair.integrable
    simpa only [sub_add_cancel] using hi.comp_sub_right 1
  · intro s hs t ht'
    exact (ph _ ((mem s).mpr hs) _ ((mem t).mpr ht')).trans
      (intervalIntegral.integral_comp_sub_right p 1).symm
  · intro s hs t ht'
    exact (pair.increments _ ((mem s).mpr hs) _ ((mem t).mpr ht')).trans
      (intervalIntegral.integral_comp_sub_right g 1).symm

end
end DiamondDimerizationEntropy.FunctionalChart
