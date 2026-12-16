module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularDefect.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularPenalty
public import DiamondDimerizationEntropy.BoundedRestriction
public import DiamondDimerizationEntropy.LinearPrimitive
public import DiamondDimerizationEntropy.AngularTrace

/-!
One Hahn–Banach separation of a convex epigraph on a fixed interval.
The bound on the angular defects is the only variational input.
No representation theorem for the full dual of L∞ is used.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularDefect
open Set MeasureTheory AngularPenalty AngularPrimitive BoundedRestriction LinearPrimitive
open AngularDomination FunctionalChart AngularCorner
noncomputable section

abbrev Defects (u v : ℝ) := ℝ × E u v

def map (u v : ℝ) : Change →ₗ[ℝ] Defects u v where
  toFun y := (prefixMap u v y.1 v, restr u v (y.2-prefixMap u v y.1))
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,Prod.mk_add_mk]
    rw [add_sub_add_comm,map_add]
  map_smul' a y := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Pi.smul_apply,
      ← smul_sub, RingHom.id_apply]
    rfl

variable {u v D : ℝ} {L : ℝ × ℝ → ℝ} {p q h : ℝ → ℝ}

theorem controls (huv : u < v) (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    {y : Change} (hy : admissible u v p q y) :
    |∫ x in Icc u v, y.1 x| ≤ ‖map u v y‖ ∧
    ∀ s ∈ Icc u v, |y.2 s - primitive u y.1 s| ≤ ‖map u v y‖ := by
  obtain ⟨hd,hw⟩ := bounds base hy
  have hp := bounded hy.1 hd
  change _ ≤ max ‖prefixMap u v y.1 v‖ ‖restr u v (y.2-prefixMap u v y.1)‖ ∧ _
  constructor
  · apply le_trans _ (le_max_left _ _)
    rw [eq_on hy.1 hd ⟨huv.le,le_rfl⟩,Real.norm_eq_abs]
    exact le_rfl
  · have B : BoundedOn u v (y.2-prefixMap u v y.1) := by
      obtain ⟨M,hM⟩ := hw
      obtain ⟨N,hN⟩ := hp
      exact ⟨M+N,fun s hs => (abs_sub _ _).trans (add_le_add (hM s hs) (hN s hs))⟩
    intro s hs
    rw [← eq_on hy.1 hd hs]
    exact (BoundedRestriction.le_norm B hs).trans (le_max_right _ _)

theorem zero_mean {f : ℝ → ℝ} (mf : Measurable f) (bf : BoundedOn u v f)
    (huv : u < v) (hm : (∫ s in Icc u v, f s) = 0) :
    map u v (f,0) = -map u v (0,primitive u f) := by
  have hv : prefixMap u v f v = 0 := (eq_on mf bf ⟨huv.le,le_rfl⟩).trans hm
  have hb := bounded mf bf
  have hb' : BoundedOn u v (primitive u f) := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun s hs => by rw [← eq_on mf bf hs]; exact hM s hs⟩
  have eq : restr u v (prefixMap u v f) = restr u v (primitive u f) := by
    apply lp.ext
    funext i
    rw [restr_apply hb,restr_apply hb',eq_on mf bf i.property]
  apply Prod.ext
  · change prefixMap u v f v = -prefixMap u v 0 v
    simp [hv]
  · change restr u v (0-prefixMap u v f) = -restr u v (primitive u f-prefixMap u v 0)
    simp [eq]

theorem variation (huv : u < v) (cost : Cost L D)
    (mp : Measurable p) (mq : Measurable q)
    (base : ∀ s ∈ Icc u v, (p s,q s) ∈ triangle)
    (estimate : Estimate u v L p q) :
    Nonempty (Variation u v L p q) := by
  obtain ⟨C,hC,h⟩ := estimate
  have lower : ∀ z ∈ graph (map u v) u v p q L, -C * ‖z.1‖ ≤ z.2 := by
    rintro z ⟨y,hy,eq,he⟩
    obtain ⟨hm,hw⟩ := controls huv base hy
    rw [eq]
    exact (h y hy _ (norm_nonneg _) hm hw).trans he
  obtain ⟨T,ht,hb⟩ := CostSeparation.separate
    (convex_graph (map u v) cost mp mq base) hC lower
  let P := T.toLinearMap.comp (map u v)
  let F := P.comp (LinearMap.inl ℝ (ℝ → ℝ) (ℝ → ℝ))
  let G := P.comp (LinearMap.inr ℝ (ℝ → ℝ) (ℝ → ℝ))
  refine ⟨F,G,C,hC,?_,?_,?_⟩
  · intro d w md mw ok
    have at_trial : T (map u v (d,w)) ≤ energy u v L p q (d,w) :=
      ht (_,_) ⟨(d,w),⟨md,mw,ok⟩,rfl,le_rfl⟩
    change P (d,0) + P (0,w) ≤ _
    rw [← map_add,show ((d,0)+(0,w) : Change) = (d,w) by simp]
    exact at_trial
  · intro f mf bf hm
    change T (map u v (f,0)) = -T (map u v (0,primitive u f))
    rw [zero_mean mf bf huv hm,map_neg]
  · intro g _ M hM hg
    change |T (map u v (0,g))| ≤ _
    apply (hb _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    change max ‖prefixMap u v 0 v‖ ‖restr u v (g-prefixMap u v 0)‖ ≤ M
    simpa using max_le (show (0:ℝ) ≤ M from hM) (BoundedRestriction.norm_le hM hg)

/-- On the interval (u-1,v-1), the slope estimate alone yields the
translated bounded support datum used by AngularCorner. -/
theorem local_supports (huv : u < v) (hD : 0 ≤ D) (cost : Cost L D)
    (hl : LipschitzWith 1 h)
    (inside : ∀ s ∈ Icc (u-1) (v-1), -1 < h s ∧ h s ≤ 0)
    (he : ∀ᵐ s ∂volume.restrict (Icc (u-1) (v-1)), (deriv h s,s*deriv h s-h s) ∈ triangle)
    (estimate : ∀ p q, Measurable p → Measurable q →
      (∀ s ∈ Icc (u-1) (v-1), (p s,q s) ∈ triangle) →
      (∀ s ∈ Icc (u-1) (v-1), s*p s-q s = h s) →
      p =ᵐ[volume.restrict (Icc (u-1) (v-1))] deriv h →
      Estimate (u-1) (v-1) L p q) : LocalSupports h L u v := by
  obtain ⟨p,q,mp,mq,base,ep,pr⟩ := AngularTrace.representatives hl he inside
  have bx := fun s hs => (base s hs).1
  have line := fun s hs => (base s hs).2
  obtain ⟨var⟩ := variation (sub_lt_sub_right huv 1) cost mp mq bx
    (estimate p q mp mq bx line ep)
  exact FunctionalChart.supports huv hD cost hl.continuous inside mp mq bx line pr var

/-- From the first-variation estimate to the homogeneous dimer corner.
The remaining analytic input is the defect estimate on intervals where
the lower barrier is not saturated. It is proved by compact variations
in the manuscript, up to the separation step. -/
theorem fan_of_defect (hD : 0 ≤ D) (cost : Cost L D) (hf : StrictOffSides L)
    (hl : LipschitzWith 1 h) (hm : Monotone h) (hb : ∀ s, h s ≤ min s 0)
    (hleft : ∀ s ≤ -1, h s = s)
    (he : ∀ᵐ s ∂volume, (deriv h s,s*deriv h s-h s) ∈ triangle)
    (estimate : ∀ a b, -1 < a → a < b → -1 < h a →
      ∀ p q, Measurable p → Measurable q →
      (∀ s ∈ Icc a b, (p s,q s) ∈ triangle) →
      (∀ s ∈ Icc a b, s*p s-q s = h s) →
      p =ᵐ[volume.restrict (Icc a b)] deriv h → Estimate a b L p q)
    (s : ℝ) : h s = min s (-1) := by
  apply fan_of_support hl.continuous cost.continuous hf hb hm hleft _ s
  intro u v hu hv hh
  apply local_supports hv hD cost hl _ (ae_restrict_of_ae he)
    (estimate _ _ (by linarith) (sub_lt_sub_right hv 1) hh)
  intro x hx
  exact ⟨hh.trans_le (hm hx.1),(le_min_iff.mp (hb x)).2⟩

end
end DiamondDimerizationEntropy.AngularDefect
