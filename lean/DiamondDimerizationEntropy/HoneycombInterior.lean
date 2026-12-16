module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneycombInterior.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneycombStationary
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Excluding boundary maxima on honeycomb slices. The sign of the
derivative in the open interval is the sign of a continuous difference
of sine products. This avoids taking logs at the endpoints. -/

@[expose] public section
namespace DiamondDimerizationEntropy.HoneycombInterior
open HoneycombStationary Real Set Filter Topology
noncomputable section

variable {f : ℝ → ℝ} {x y z u : ℝ}

def Maximizes (f : ℝ → ℝ) (x y z : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 → b-c = y-z →
    f a + f b + f c ≤ f x + f y + f z

private def s (t : ℝ) := 2 * sin (π*t)

private theorem spos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < s t :=
  mul_pos two_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos))

private def gap (x y z u : ℝ) :=
  s (y-u) * s (z-u) - s (x+2*u)^2

private theorem sign (hs : x+y+z = 1) (df : ∀ t ∈ Ioo (0 : ℝ) 1, Slope f t)
    (hx : 0 < x+2*u) (hy : 0 < y-u) (hz : 0 < z-u) :
    (0 < gap x y z u → 0 < deriv (variation f x y z) u) ∧
    (gap x y z u < 0 → deriv (variation f x y z) u < 0) := by
  have ix : x+2*u ∈ Ioo (0 : ℝ) 1 := ⟨hx, by linarith⟩
  have iy : y-u ∈ Ioo (0 : ℝ) 1 := ⟨hy, by linarith⟩
  have iz : z-u ∈ Ioo (0 : ℝ) 1 := ⟨hz, by linarith⟩
  have dx := df _ ix
  have dy := df _ iy
  have dz := df _ iz
  unfold Slope at dx dy dz
  have hi := hasDerivAt_id' u
  have ax := dx.comp_of_eq u ((hi.const_mul 2).const_add x) rfl
  have ay := dy.comp_of_eq u (hi.const_sub y) rfl
  have az := dz.comp_of_eq u (hi.const_sub z) rfl
  have he : deriv (variation f x y z) u =
      log (s (y-u) * s (z-u)) - log (s (x+2*u)^2) := by
    rw [log_mul (spos iy).ne' (spos iz).ne', log_pow]
    exact (((ax.add ay).add az).deriv).trans (by unfold s; push_cast; ring)
  rw [he]
  unfold gap
  exact ⟨fun h => sub_pos.mpr (log_lt_log (pow_pos (spos ix) 2) (sub_pos.mp h)),
    fun h => sub_neg.mpr (log_lt_log (mul_pos (spos iy) (spos iz)) (sub_neg.mp h))⟩

private theorem cont {D : Set ℝ} (hs : x+y+z = 1) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ D, 0 ≤ x+2*t ∧ 0 ≤ y-t ∧ 0 ≤ z-t) :
    ContinuousOn (variation f x y z) D := by
  have cx : ContinuousOn (fun t => f (x+2*t)) D := by
    apply hc.comp (f := fun t => x+2*t) (by fun_prop)
    intro t ht
    obtain ⟨a,b,c⟩ := hd t ht
    exact ⟨a, by dsimp; linarith⟩
  have cy : ContinuousOn (fun t => f (y-t)) D := by
    apply hc.comp (f := fun t => y-t) (by fun_prop)
    intro t ht
    obtain ⟨a,b,c⟩ := hd t ht
    exact ⟨b, by dsimp; linarith⟩
  have cz : ContinuousOn (fun t => f (z-t)) D := by
    apply hc.comp (f := fun t => z-t) (by fun_prop)
    intro t ht
    obtain ⟨a,b,c⟩ := hd t ht
    exact ⟨c, by dsimp; linarith⟩
  exact (cx.add cy).add cz

theorem interior_max (hs : x+y+z = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hj : y-z ≠ 0) (hb : |y-z| < 1)
    (hc : ContinuousOn f (Icc 0 1)) (df : ∀ t ∈ Ioo (0 : ℝ) 1, Slope f t)
    (hm : Maximizes f x y z) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ IsLocalMax (variation f x y z) 0 := by
  have bound : ∀ t : ℝ, 0 ≤ x+2*t → 0 ≤ y-t → 0 ≤ z-t →
      variation f x y z t ≤ variation f x y z 0 := by
    intro t a b c
    simpa only [variation, mul_zero, add_zero, sub_zero] using
      hm _ _ _ a b c (by linarith) (by ring)
  have cg : Continuous (gap x y z) := by unfold gap s; fun_prop
  obtain ⟨lo,hi⟩ := abs_lt.mp hb
  have px : 0 < x := by
    by_contra! hn
    have ex : x = 0 := by linarith
    have py : 0 < y := by linarith
    have pz : 0 < z := by linarith
    have gp : 0 < gap x y z 0 := by
      have h := mul_pos (spos (t := y) ⟨py, by linarith⟩) (spos (t := z) ⟨pz, by linarith⟩)
      simpa [gap, ex, s] using h
    obtain ⟨a,b,_,hnbr,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (cg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds gp))
    obtain ⟨ha,hb'⟩ := Icc_mem_nhds_iff.mp hnbr
    let d := min b (min y z)
    have pd : 0 < d := lt_min hb' (lt_min py pz)
    have db : d ≤ b := min_le_left _ _
    have ⟨dy,dz⟩ := le_min_iff.mp (show d ≤ min y z from min_le_right _ _)
    have mono : StrictMonoOn (variation f x y z) (Icc 0 d) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · apply cont hs hc
        rintro t ⟨tl,tu⟩
        exact ⟨by linarith, by linarith, by linarith⟩
      rw [interior_Icc]
      rintro t ⟨tl,tu⟩
      exact (sign hs df (by linarith) (by linarith) (by linarith)).1
        (hsub (show t ∈ Icc a b from ⟨by linarith, by linarith⟩))
    exact (mono (left_mem_Icc.mpr pd.le) (right_mem_Icc.mpr pd.le) pd).not_ge
      (bound d (by linarith) (by linarith) (by linarith))
  have pyz : 0 < y ∧ 0 < z := by
    by_contra hn
    have gn : gap x y z 0 < 0 := by
      have lx : x < 1 := by
        by_contra! hn'
        exact hj (by linarith)
      have h := sq_pos_of_ne_zero (spos (t := x) ⟨px,lx⟩).ne'
      have hzero : y = 0 ∨ z = 0 := by
        by_cases e : y = 0
        · exact .inl e
        · exact .inr (le_antisymm (not_lt.mp fun p => hn ⟨hy.lt_of_ne (Ne.symm e),p⟩) hz)
      rcases hzero with e | e <;> simpa [gap, e, s] using h
    obtain ⟨a,b,_,hnbr,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (cg.continuousAt.preimage_mem_nhds (Iio_mem_nhds gn))
    obtain ⟨ha,hb'⟩ := Icc_mem_nhds_iff.mp hnbr
    let d := max a (-x/2)
    have nd : d < 0 := max_lt ha (by linarith)
    have ad : a ≤ d := le_max_left _ _
    have xd : -x/2 ≤ d := le_max_right _ _
    have anti : StrictAntiOn (variation f x y z) (Icc d 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · apply cont hs hc
        rintro t ⟨tl,tu⟩
        exact ⟨by linarith, by linarith, by linarith⟩
      rw [interior_Icc]
      rintro t ⟨tl,tu⟩
      exact (sign hs df (by linarith) (by linarith) (by linarith)).2
        (hsub (show t ∈ Icc a b from ⟨by linarith, by linarith⟩))
    exact (anti (left_mem_Icc.mpr nd.le) (right_mem_Icc.mpr nd.le) nd).not_ge
      (bound d (by linarith) (by linarith) (by linarith))
  refine ⟨px,pyz.1,pyz.2,?_⟩
  filter_upwards [Ioo_mem_nhds (show -x/2 < 0 by linarith) (lt_min pyz.1 pyz.2)] with t ht
  obtain ⟨tl,tu⟩ := ht
  obtain ⟨ty,tz⟩ := lt_min_iff.mp tu
  exact bound t (by linarith) (by linarith) (by linarith)

theorem transverse_pos (hs : x+y+z = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hj : y-z ≠ 0) (hc : ContinuousOn f (Icc 0 1))
    (df : ∀ t ∈ Ioo (0 : ℝ) 1, Slope f t) (hm : Maximizes f x y z) :
    0 < (y+z-2*x)/3 :=
  HoneycombStationary.transverse_pos hs hx hy hz hj df fun hb =>
    interior_max hs hx hy hz hj hb hc df hm

end
end DiamondDimerizationEntropy.HoneycombInterior
