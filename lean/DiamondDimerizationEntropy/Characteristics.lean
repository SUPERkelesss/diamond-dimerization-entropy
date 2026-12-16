module

public import DiamondDimerizationEntropy.LimitSlopes
public import DiamondDimerizationEntropy.DimerFan
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Characteristic inequalities for the triangular slope constraint

The slack x-H is nondecreasing on the forward cone in x. Dilation
preserves this order, which forces an entire frozen ray in the limit.
The two edges of the cone give both bounds on the angular flux.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Characteristics
open Filter Topology MeasureTheory Set CornerScaling LimitSlopes
open AngularCorner HomogeneousChart
noncomputable section

def Cone (H : Height) : Prop :=
  ∀ x y z t, 0 ≤ z → 0 ≤ t → |t-z| ≤ y-x → H y t - H x z ≤ y-x

variable {H U : Height} {h : ℝ → ℝ} {s d : ℝ}

theorem cone_limit (hc : Converges H U) (hc' : Cone H) : Cone U := by
  intro x y z t hz ht hd
  apply le_of_tendsto ((hc y t ht).sub (hc x z hz))
  filter_upwards with n
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := hc' (x/n.factorial) (y/n.factorial) (z/n.factorial) (t/n.factorial)
    (by positivity) (by positivity) (by
      rw [← sub_div,← sub_div,abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right hd hp.le)
  unfold dilation
  rw [← mul_sub]
  apply (mul_le_mul_of_nonneg_left h hp.le).trans
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

theorem frozen (hc : Converges H U) (hb : LocalCorner H) (hcone : Cone U)
    (hs : s ≤ -1) : U s 1 = s := by
  have ht := limit_bounds hc hb (s+1) 0 le_rfl
  rw [min_eq_left (show s+1 ≤ 0 by linarith)] at ht
  have hlo := hcone s (s+1) 1 0 zero_le_one le_rfl (by simp)
  have hup := (limit_bounds hc hb s 1 zero_le_one).2.trans (min_le_left _ _)
  linarith [ht.1]

theorem profile_horizontal (hs : Horizontal U) :
    LipschitzWith 1 (fun s => U s 1) ∧ Monotone (fun s => U s 1) := by
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr ?_,
    fun x y hxy => sub_nonneg.mp (hs 1 zero_le_one x y hxy).1⟩
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with hxy|hyx
  · obtain ⟨lo,hi⟩ := hs 1 zero_le_one x y hxy
    rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hi
  · obtain ⟨lo,hi⟩ := hs 1 zero_le_one y x hyx
    rw [abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hi

theorem direction (hcone : Cone U) (hom : ∀ x z, 0 < z → U x z = z*h (x/z))
    (hs : DifferentiableAt ℝ h s) (hd : |d| ≤ 1) :
    deriv h s - d*flux h s ≤ 1 := by
  let z (r : ℝ) := 1+d*r
  have dz : HasDerivAt z d 0 := by
    simpa [z] using! (((hasDerivAt_id' (0:ℝ)).const_mul d).const_add 1)
  have hz : z 0 = 1 := by simp [z]
  have dn : HasDerivAt (fun r : ℝ => s+r) 1 0 := (hasDerivAt_id' _).const_add s
  have dr : HasDerivAt (fun r => (s+r)/z r) (1-s*d) 0 := by
    simpa [hz] using! dn.div dz (show z 0 ≠ 0 by rw [hz]; norm_num)
  have hh : HasDerivAt h (deriv h s) ((s+0)/z 0) := by
    simpa [hz] using hs.hasDerivAt
  let V (r : ℝ) := z r * h ((s+r)/z r)
  have dv : HasDerivAt V (deriv h s - d*flux h s) 0 := by
    convert dz.mul (hh.comp (0:ℝ) dr) using 1
    · rfl
    · simp [hz,flux]
      ring
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((dv).hasDerivWithinAt (s := Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (dz.continuousAt.eventually (lt_mem_nhds (show 0 < z 0 by rw [hz]; norm_num)))] with r hr hzr
  change 0 < r at hr
  change 0 < z r at hzr
  have h := hcone s (s+r) 1 (z r) zero_le_one hzr.le (by
    unfold z
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_left hr.le hd)
  rw [slope_def_field,sub_zero,div_le_iff₀ hr,one_mul]
  rw [hom _ _ hzr,hom _ _ zero_lt_one,add_sub_cancel_left] at h
  simpa [V,hz] using h

theorem slopes (hcone : Cone U) (hom : ∀ x z, 0 < z → U x z = z*h (x/z))
    (hl : LipschitzWith 1 h) (hm : Monotone h) :
    ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ triangle := by
  filter_upwards [hl.ae_differentiableAt] with s hs
  have lo := direction hcone hom hs (d := -1) (by norm_num)
  have hi := direction hcone hom hs (d := 1) (by norm_num)
  exact ⟨hm.deriv_nonneg,by simpa using lo,by simpa using hi⟩

end
end DiamondDimerizationEntropy.Characteristics
