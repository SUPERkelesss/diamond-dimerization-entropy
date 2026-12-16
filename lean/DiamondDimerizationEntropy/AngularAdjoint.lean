module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AngularAdjoint.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularPrimitive
public import DiamondDimerizationEntropy.IntervalDensity
import Mathlib.Tactic.FieldSimp

/-! The adjoint of the anchored primitive integrates from the argument to the
right endpoint. The mean-zero condition leaves a single constant to determine. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularAdjoint
open AngularPrimitive IntervalDensity MeasureTheory Set Filter
noncomputable section

variable {u v : ℝ} {f g : ℝ → ℝ}

theorem triangle (hf : IntegrableOn f (Icc u v)) (hg : IntegrableOn g (Icc u v)) :
    IntegrableOn (fun x => f x * ∫ y in Icc x v, g y) (Icc u v) ∧
    (∫ y in Icc u v, primitive u f y * g y) = ∫ x in Icc u v, f x * ∫ y in Icc x v, g y := by
  let μ := volume.restrict (Icc u v)
  let K (x y : ℝ) := if x ≤ y then f x * g y else 0
  have hk : Integrable (Function.uncurry K) (μ.prod μ) :=
    (Integrable.mul_prod hf hg).indicator (measurableSet_le measurable_fst measurable_snd)
  have he : (fun x => ∫ y, K x y ∂μ) =ᵐ[μ] (fun x => f x * ∫ y in Icc x v, g y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := u) (b := v))] with x hx
    have hi : Icc u v ∩ Ici x = Icc x v := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1,h.2⟩,h.1⟩⟩
    change (∫ y in Icc u v, (Ici x).indicator (fun t => f x * g t) y) = _
    rw [setIntegral_indicator measurableSet_Ici, hi, integral_const_mul]
  have hd : (fun y => ∫ x, K x y ∂μ) =ᵐ[μ] (fun y => primitive u f y * g y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := u) (b := v))] with y hy
    have hi : Icc u v ∩ Iic y = Icc u y := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hy.2⟩,h.2⟩⟩
    change (∫ x in Icc u v, (Iic y).indicator (fun t => f t * g y) x) = _
    rw [setIntegral_indicator measurableSet_Iic, hi, integral_mul_const, primitive]
  exact ⟨hk.integral_prod_left.congr he,
    (integral_congr_ae hd).symm.trans ((integral_integral_swap hk).symm.trans (integral_congr_ae he))⟩

variable {F G : Functional}

theorem representation (huv : u < v)
    (hFG : ∀ f, Measurable f → BoundedOn u v f → (∫ x in Icc u v, f x) = 0 →
      F f = -G (primitive u f))
    (hg : IntegrableOn g (Icc u v))
    (hG : ∀ f, Measurable f → BoundedOn u v f → G f = ∫ s in Icc u v, f s * g s) :
    ∃ c : ℝ, ∀ f, Measurable f → BoundedOn u v f →
      F f = ∫ s in Icc u v, f s * (c - ∫ y in Icc s v, g y) := by
  let T := fun s => ∫ y in Icc s v, g y
  let c := (F 1 + ∫ s in Icc u v, T s) / (v-u)
  refine ⟨c, fun f mf bf => ?_⟩
  obtain ⟨M,hM⟩ := bf
  have hf : IntegrableOn f (Icc u v) :=
    IntegrableOn.of_bound isCompact_Icc.measure_lt_top mf.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        rw [Real.norm_eq_abs]; exact hM x hx)
  let m := (∫ s in Icc u v, f s) / (v-u)
  let k := f - m • (1 : ℝ → ℝ)
  have hk (s : ℝ) : k s = f s - m := by simp [k]
  have mk : Measurable k := by
    rw [show k = fun s => f s - m from funext hk]
    exact mf.sub measurable_const
  have bk : BoundedOn u v k := by
    refine ⟨M + |m|, fun s hs => ?_⟩
    rw [hk]
    exact (abs_sub _ _).trans (add_le_add (hM s hs) le_rfl)
  have hp := sub_pos.mpr huv
  have hm : IntegrableOn (fun _ => m) (Icc u v) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have ik : IntegrableOn k (Icc u v) := by
    rw [show k = fun s => f s - m from funext hk]
    exact hf.sub hm
  have hz : (∫ s in Icc u v, k s) = 0 := by
    simp_rw [hk]
    rw [integral_sub hf hm, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal hp.le, smul_eq_mul]
    unfold m
    rw [mul_div_cancel₀ _ hp.ne', sub_self]
  have bp : BoundedOn u v (primitive u k) := ⟨_, fun _ hx => primitive_bound ik hx⟩
  have h := hFG k mk bk hz
  rw [hG _ (measurable_primitive _ mk) bp, (triangle ik hg).2] at h
  have it : IntegrableOn T (Icc u v) := by
    simpa [T] using (triangle (integrableOn_const (C := (1:ℝ))
      isCompact_Icc.measure_lt_top.ne) hg).1
  have ift : IntegrableOn (fun s => f s * T s) (Icc u v) := (triangle hf hg).1
  change F (f - m • 1) = -(∫ s in Icc u v, k s * T s) at h
  simp_rw [hk, sub_mul] at h
  rw [map_sub, map_smul, smul_eq_mul, integral_sub ift (it.const_mul m),
    integral_const_mul] at h
  change F f = ∫ s in Icc u v, f s * (c - T s)
  simp_rw [mul_sub]
  rw [integral_sub (hf.mul_const c) ift, integral_mul_const]
  unfold c m at *
  field_simp at h ⊢
  linarith

end
end DiamondDimerizationEntropy.AngularAdjoint
