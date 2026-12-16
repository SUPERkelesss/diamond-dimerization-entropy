module

public import DiamondDimerizationEntropy.CylinderStokes
public import DiamondDimerizationEntropy.LogGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Vanishing of the weighted square

For a Lipschitz pair K,W assume K_x ≥ 0 and dK ∧ dW vanishes.
Test with Y = min(0,z-T) W². The integral identity implies that
K_x W² vanishes. The implication K_x=0 → W_z=0 then propagates
the zero boundary value along almost every vertical line.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Cylinder
open Set Filter Topology MeasureTheory SlabIntegral
noncomputable section

variable {K W : Pt → ℝ} {T : ℝ}

def test (T : ℝ) (W : Pt → ℝ) (p : Pt) : ℝ := min 0 (p.2-T) * (W p * W p)
def density (K W : Pt → ℝ) (T : ℝ) (p : Pt) :=
  if p.2 < T then deriv (fun x => K (x,p.2)) p.1 * W p ^ 2 else 0

def Tangent (K W : Pt → ℝ) (p : Pt) : Prop :=
  ∃ kx kz wx wz : ℝ, Grad K p kx kz ∧ Grad W p wx wz ∧
    0 ≤ kx ∧ kx*wz-kz*wx = 0 ∧ (kx = 0 → wz = 0)

theorem test_lip (T : ℝ) (hw : LocallyLipschitz W) : LocallyLipschitz (test T W) := by
  have hs : ContDiff ℝ 1 (fun x : Pt => x.2-T) := by fun_prop
  exact LogGeometry.lip_mul ((LocallyLipschitz.const 0).min hs.locallyLipschitz)
    (LogGeometry.lip_mul hw hw)

theorem test_grad {p : Pt} (ht : p.2 ≠ T) (hh : Tangent K W p) :
    0 ≤ density K W T p ∧ ∃ kx kz yx yz : ℝ,
      Grad K p kx kz ∧ Grad (test T W) p yx yz ∧ density K W T p = kx*yz-kz*yx := by
  obtain ⟨kx,kz,wx,wz,hk,hw,hn,he,_⟩ := hh
  rcases lt_or_gt_of_ne ht with hi|hi
  · have h : HasDerivAt (fun z => min 0 (z-T)) 1 p.2 := by
      apply ((hasDerivAt_id' p.2).sub_const T).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hi] with z hz
      exact min_eq_right (sub_nonpos.mpr hz.le)
    have h₁ := (hw.1.mul hw.1).const_mul (min 0 (p.2-T))
    have h₂ := h.mul (hw.2.mul hw.2)
    rw [density,ite_eq_left hi,hk.1.deriv]
    refine ⟨mul_nonneg hn (sq_nonneg _),kx,kz,_,_,hk,⟨h₁,h₂⟩,?_⟩
    simp only [Pi.mul_apply,Prod.mk.eta]
    linear_combination -2*(min 0 (p.2-T))*W p * he
  · rw [density,ite_eq_right (not_lt.mpr hi.le)]
    refine ⟨le_rfl,kx,kz,0,0,hk,⟨?_,?_⟩,by ring⟩
    · apply (hasDerivAt_const p.1 (0:ℝ)).congr_of_eventuallyEq
      exact .of_forall fun _ => by simp [test,min_eq_left (sub_nonneg.mpr hi.le)]
    · apply (hasDerivAt_const p.2 (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hi] with z hz
      simp [test,min_eq_left (sub_nonneg.mpr hz.le)]

structure Pair (K W : Pt → ℝ) : Prop where
  kLip : LocallyLipschitz K
  wLip : LocallyLipschitz W
  kPeriod : ∃ b, ∀ p, K (X 1 p) = K p + b
  wPeriod : ∀ p, W (X 1 p) = W p
  bottom : ∀ p, p.2 ≤ 0 → W p = 0
  tangent : ∀ᵐ p ∂μ, p.1 ∈ Icc (0:ℝ) 1 → 0 < p.2 → Tangent K W p

theorem avoid_level (t : ℝ) : ∀ᵐ p ∂μ, p.2 ≠ t :=
  Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ z : ℝ, z ≠ t by rw [ae_iff]; simp)

theorem density_zero (h : Pair K W) (ht : 0 ≤ T) :
    ∀ᵐ p ∂μ.restrict (slab T), density K W T p = 0 := by
  have ht' : ∀ᵐ p ∂μ.restrict (slab T), 0 ≤ density K W T p ∧ ∃ kx kz yx yz : ℝ,
      Grad K p kx kz ∧ Grad (test T W) p yx yz ∧ density K W T p = kx*yz-kz*yx := by
    filter_upwards [ae_restrict_of_ae (avoid_level 0),ae_restrict_of_ae (avoid_level T),
      ae_restrict_of_ae h.tangent,ae_restrict_mem (compact_slab T).measurableSet]
      with p h₀ h₁ he hp
    exact test_grad h₁ (he hp.1 (lt_of_le_of_ne hp.2.1 h₀.symm))
  have py (p : Pt) : test T W (X 1 p) = test T W p := by
    unfold test
    rw [h.wPeriod]
    rfl
  have sy (p : Pt) (hp : p.2 ≤ 0 ∨ T ≤ p.2) : test T W p = 0 := by
    rcases hp with he|he
    · simp [test,h.bottom _ he]
    · simp [test,min_eq_left (sub_nonneg.mpr he)]
  obtain ⟨b,hb⟩ := h.kPeriod
  obtain ⟨hi,he⟩ := stokes (f := density K W T) ht h.kLip (test_lip _ h.wLip) hb py sy
    (ht'.mono fun _ hp => hp.2)
  exact (integral_eq_zero_iff_of_nonneg_ae (ht'.mono fun _ hp => hp.1) hi).mp he

theorem vertical_zero (h : Pair K W) (ht : 0 ≤ T) :
    ∀ᵐ p ∂μ.restrict (slab T), p.2 ≤ T →
      HasDerivAt (fun z => W (p.1,z) * W (p.1,z)) 0 p.2 := by
  filter_upwards [density_zero h ht,ae_restrict_of_ae h.tangent,
    ae_restrict_of_ae (avoid_level 0),ae_restrict_of_ae (avoid_level T),
    ae_restrict_mem (compact_slab T).measurableSet] with p ha hb h₀ h₁ hp hpp
  obtain ⟨kx,kz,wx,wz,hk,hw,_,_,hflat⟩ := hb hp.1 (lt_of_le_of_ne hp.2.1 h₀.symm)
  rw [density,ite_eq_left (lt_of_le_of_ne hpp h₁),hk.1.deriv] at ha
  have he : wz * W p + W p * wz = 0 := by
    rcases mul_eq_zero.mp ha with e|e
    · rw [hflat e]; ring
    · have hw' := sq_eq_zero_iff.mp e
      rw [hw']; ring
  rw [← he]
  exact hw.2.mul hw.2

theorem vanish (h : Pair K W) {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    W (x,z) = 0 := by
  have he := vertical_zero h hz
  unfold slab μ at he
  rw [← Measure.prod_restrict] at he
  have eq : (fun x => W (x,z)) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun _ => (0:ℝ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
    let f := fun y : ℝ => W (t,y) * W (t,y)
    have hs : LocallyLipschitz f :=
      (LogGeometry.lip_mul h.wLip h.wLip).comp
        (show ContDiff ℝ 1 (fun y : ℝ => (t,y)) by fun_prop).locallyLipschitz
    obtain ⟨_,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc (a := 0) (b := z)) hs.locallyLipschitzOn
    have hD : ∀ᵐ y, y ∈ uIcc 0 z → HasDerivAt f 0 y := by
      filter_upwards [ae_imp_of_ae_restrict ht] with y hy hy'
      rw [uIcc_of_le hz] at hy'
      exact hy ⟨hy'.1,by linarith [hy'.2]⟩ hy'.2
    obtain ⟨c,hc⟩ := hL.absolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero hD
    have eq := (hc z (right_mem_uIcc)).trans (hc 0 (left_mem_uIcc)).symm
    have hzero : W (t,z) * W (t,z) = 0 := by
      simpa only [f,h.bottom (t,0) le_rfl,mul_zero] using eq
    exact mul_self_eq_zero.mp hzero
  have hc : Continuous (fun x => W (x,z)) := h.wLip.continuous.comp
    (continuous_id.prodMk continuous_const)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one eq hc.continuousOn continuousOn_const hx

end
end DiamondDimerizationEntropy.Cylinder
