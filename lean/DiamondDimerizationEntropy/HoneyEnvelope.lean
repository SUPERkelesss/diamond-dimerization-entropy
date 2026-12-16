module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyEnvelope.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyWinner
public import DiamondDimerizationEntropy.LobachevskyEnds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! On the open part of a segment in the saturated face, compare the
supporting planes at both endpoints of a secant. The resulting entropy
derivative agrees with the derivative of the Lobachevsky sum. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open PairGraph Real Set Filter Topology
noncomputable section
variable {a b : Tilt} {t : ℝ}

private theorem supporting_deriv {F D : ℝ → ℝ} (ht : t ∈ Ioo 0 1)
    (c : ContinuousAt D t)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, F y - F x ≤ (y-x)*D x) :
    HasDerivAt F (D t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have u : Tendsto D (𝓝[≠] t) (𝓝 (D t)) := c.continuousWithinAt
  have v : Tendsto (fun _ : ℝ => D t) (𝓝[≠] t) (𝓝 (D t)) := tendsto_const_nhds
  have both : ∀ᶠ y in 𝓝[≠] t,
      min (D t) (D y) ≤ slope F t y ∧ slope F t y ≤ max (D t) (D y) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with y ne hy
    have lo : (y-t)*D y ≤ F y-F t := by linarith only [h y hy t ht]
    have hi := h t ht y hy
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ t from ne) with lt | gt
    · exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg (sub_neg.mpr lt)).mpr
        (by rwa [mul_comm] at hi)), (div_le_iff_of_neg (sub_neg.mpr lt)).mpr
        (by rw [mul_comm]; exact (mul_le_mul_of_nonpos_left (le_max_right _ _)
          (sub_neg.mpr lt).le).trans lo)⟩
    · exact ⟨(min_le_right _ _).trans ((le_div_iff₀ (sub_pos.mpr gt)).mpr
        (by rwa [mul_comm] at lo)), (div_le_iff₀ (sub_pos.mpr gt)).mpr
        (by rw [mul_comm]; exact hi.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (sub_pos.mpr gt).le))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using v.min u) (by simpa only [max_self] using v.max u)
    (both.mono fun _ p => p.1) (both.mono fun _ p => p.2)

def segment (a b : Tilt) (t : ℝ) := mix (1-t) t a b

def lobSum (x : Tilt) :=
  Lobachevsky.f (x 0) + Lobachevsky.f (x 1) + Lobachevsky.f (x 2)

theorem segment_mem (ha : a ∈ face) (hb : b ∈ face) (ht : t ∈ Icc 0 1) :
    segment a b t ∈ face :=
  ⟨mix_mem ha.1 hb.1 (sub_nonneg.mpr ht.2) ht.1 (by ring),
    by simp [segment,mix,ha.2,hb.2]⟩

private theorem segment_open (ha : a ∈ face) (hb : OpenFace b) (ht : t ∈ Ioo 0 1) :
    OpenFace (segment a b t) := by
  refine ⟨segment_mem ha hb.1 (Ioo_subset_Icc_self ht),fun i ne => ?_⟩
  have l := mul_nonneg (sub_nonneg.mpr ht.2.le) (ha.1.1 i).1
  have r := mul_pos ht.1 (hb.2 i ne).1
  have u := mul_le_mul_of_nonneg_left (ha.1.1 i).2 (sub_nonneg.mpr ht.2.le)
  have v := mul_lt_mul_of_pos_left (hb.2 i ne).2 ht.1
  unfold segment mix
  constructor <;> linarith only [l,r,u,v]

private def rate (a b q : Tilt) : ℝ :=
  -log (2*sin (π*q 0)) * (b 0-a 0) + -log (2*sin (π*q 1)) * (b 1-a 1) +
    -log (2*sin (π*q 2)) * (b 2-a 2)

private theorem rate_eq (ha : a ∈ face) (hb : b ∈ face) {q : Tilt} (hq : OpenFace q) :
    rate a b q = work (sineField q) a - work (sineField q) b := by
  rw [work,work,Fin.sum_univ_four,Fin.sum_univ_four,ha.2,hb.2]
  unfold rate sineField
  rw [log_mul two_ne_zero (sine_pos (hq.2 0 (by decide))).ne',
      log_mul two_ne_zero (sine_pos (hq.2 1 (by decide))).ne',
      log_mul two_ne_zero (sine_pos (hq.2 2 (by decide))).ne']
  linear_combination log 2 * (face_sum ha) - log 2 * (face_sum hb)

private theorem entropy_deriv (ha : a ∈ face) (hb : OpenFace b) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun u => entropy (segment a b u)) (rate a b (segment a b t)) t := by
  apply supporting_deriv (D := fun u => rate a b (segment a b u)) ht
  · have c (i : Fin 4) (ne : i ≠ 3) :
        ContinuousAt (fun u => log (2*sin (π*segment a b u i))) t := by
      exact (show Continuous (fun u => 2*sin (π*segment a b u i)) by
        unfold segment mix; fun_prop).continuousAt.log
        (mul_ne_zero two_ne_zero (sine_pos ((segment_open ha hb ht).2 i ne)).ne')
    exact (((c 0 (by decide)).neg.mul continuousAt_const).add
      ((c 1 (by decide)).neg.mul continuousAt_const)).add
      ((c 2 (by decide)).neg.mul continuousAt_const)
  intro x hx y hy
  have q := segment_open ha hb hx
  have h := face_bound (sineField (segment a b x)) (segment_open ha hb hy).1
  rw [← (sine_winner q).2] at h
  simp only [segment,work_mix] at h
  rw [rate_eq ha hb.1 q]
  unfold segment
  linarith only [h]

private theorem lob_deriv (ha : a ∈ face) (hb : OpenFace b) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun u => lobSum (segment a b u)) (rate a b (segment a b t)) t := by
  have d (i : Fin 4) (ne : i ≠ 3) :
      HasDerivAt (fun u => Lobachevsky.f (segment a b u i))
        (-log (2*sin (π*segment a b t i)) * (b i-a i)) t := by
    have dx : HasDerivAt (fun u => segment a b u i) (b i-a i) t := by
      have id := hasDerivAt_id' t
      convert ((id.const_sub 1).mul_const (a i)).add (id.mul_const (b i)) using 1
      · funext u; simp [segment,mix,Pi.add_apply]
      · ring
    have h := Lobachevsky.slope _ ((segment_open ha hb ht).2 i ne)
    unfold HoneycombStationary.Slope at h
    exact h.comp t dx
  exact ((d 0 (by decide)).add (d 1 (by decide))).add (d 2 (by decide))

/-- The endpoints only require continuity. In particular the initial
point may lie on an edge or at a vertex of the triangle. -/
theorem difference_eq (ha : a ∈ face) (hb : OpenFace b) :
    entropy b - lobSum b = entropy a - lobSum a := by
  let F := fun t => entropy (segment a b t) - lobSum (segment a b t)
  have c : Continuous (segment a b) := by unfold segment mix; fun_prop
  have l (i : Fin 4) : ContinuousOn (fun t => Lobachevsky.f (segment a b t i)) (Icc 0 1) :=
    Lobachevsky.cont.comp ((continuous_apply i).comp c).continuousOn
      (fun _ ht => (segment_mem ha hb.1 ht).1.1 i)
  have cf : ContinuousOn F (Icc 0 1) :=
    (entropy_continuous.comp c.continuousOn (fun _ ht =>
      (segment_mem ha hb.1 ht).1)).sub (((l 0).add (l 1)).add (l 2))
  have d : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    simpa only [F,Pi.sub_def,sub_self] using (entropy_deriv ha hb ht).sub (lob_deriv ha hb ht)
  obtain ⟨_,_,h⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) zero_lt_one cf d
  have e₀ : segment a b 0 = a := by funext i; simp [segment,mix]
  have e₁ : segment a b 1 = b := by funext i; simp [segment,mix]
  simpa [F,e₀,e₁,sub_eq_zero] using h.symm

end
end DiamondDimerizationEntropy.Honey
