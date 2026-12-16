module

public import DiamondDimerizationEntropy.SlabIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FunProp

/-!
# An exact shift identity on a cylinder

K can have an additive horizontal period. Y is periodic and vanishes
outside 0 < z < T. The forward differences of K are paired with the
backward differences of Y, so both mixed shifts cancel exactly.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Cylinder
open Set Filter Topology MeasureTheory SlabIntegral
noncomputable section

abbrev Pt := ℝ × ℝ
def slab (T : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (T+1)
def X (a : ℝ) (p : Pt) : Pt := (p.1+a,p.2)
def Z (a : ℝ) (p : Pt) : Pt := (p.1,p.2+a)

variable {T a : ℝ} {f K Y : Pt → ℝ}

theorem compact_slab (T : ℝ) : IsCompact (slab T) := isCompact_Icc.prod isCompact_Icc

theorem on_slab (T : ℝ) (hf : Continuous f) : IntegrableOn f (slab T) μ :=
  hf.continuousOn.integrableOn_compact (compact_slab _)

theorem moveX (T a : ℝ) (hf : Continuous f) (hp : ∀ p, f (X 1 p) = f p) :
    (∫ p in slab T, f (X (-a) p) ∂μ) = ∫ p in slab T, f p ∂μ := by
  have hc : Continuous (fun p => f (X (-a) p)) := by unfold X; fun_prop
  unfold slab μ
  rw [← setIntegral_prod_swap,← setIntegral_prod_swap _ _ f]
  rw [setIntegral_prod _ (by
        exact (hc.comp continuous_swap).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)),
      setIntegral_prod _ (by
        exact (hf.comp continuous_swap).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  let g := fun x : ℝ => f (x,z)
  have hg : Function.Periodic g 1 := fun x => hp (x,z)
  change (∫ x in Icc (0:ℝ) 1, g (x + -a)) = ∫ x in Icc (0:ℝ) 1, g x
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_add_right]
  rw [zero_add,add_comm (1:ℝ) (-a)]
  simpa only [zero_add] using hg.intervalIntegral_add_eq (-a) 0

theorem shift_interval {g : ℝ → ℝ} (hg : Continuous g) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hs : ∀ z, z ≤ 0 ∨ T ≤ z → g z = 0) (ht : 0 ≤ T) :
    (∫ z in Icc (0:ℝ) (T+1), g (z-a)) = ∫ z in Icc (0:ℝ) (T+1), g z := by
  have hp : 0 ≤ T+1 := by linarith
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp,← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_comp_sub_right,zero_sub]
  have left : (∫ z in (-a)..0, g z) = 0 := by
    have e : (∫ z in (-a)..0, g z) = ∫ _ in (-a)..0, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (neg_nonpos.mpr ha)]
      exact fun x hx => hs x (.inl hx.2)
    simp [e]
  have right : (∫ z in (T+1-a)..(T+1), g z) = 0 := by
    have e : (∫ z in (T+1-a)..(T+1), g z) = ∫ _ in (T+1-a)..(T+1), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (sub_le_self _ ha)]
      exact fun x hx => hs x (.inr (by linarith [hx.1]))
    simp [e]
  have add (x y z : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable x y (μ := volume)) (hg.intervalIntegrable y z (μ := volume))
  rw [← add (-a) 0 _,left,zero_add,← add 0 (T+1-a) (T+1),right,add_zero]

theorem moveZ (ht : 0 ≤ T) (ha : 0 ≤ a) (hb : a ≤ 1) (hf : Continuous f)
    (hs : ∀ p, p.2 ≤ 0 ∨ T ≤ p.2 → f p = 0) :
    (∫ p in slab T, f (Z (-a) p) ∂μ) = ∫ p in slab T, f p ∂μ := by
  have hc : Continuous (fun p => f (Z (-a) p)) := by unfold Z; fun_prop
  unfold slab μ
  rw [setIntegral_prod _ (on_slab T hc),setIntegral_prod _ (on_slab T hf)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  exact shift_interval (g := fun z => f (x,z)) (by fun_prop) ha hb (fun z => hs (x,z)) ht

def detStep (K Y : Pt → ℝ) (a : ℝ) (p : Pt) : ℝ :=
  ((K (X a p)-K p) * (Y p-Y (Z (-a) p)) -
   (K (Z a p)-K p) * (Y p-Y (X (-a) p))) / a^2

theorem sum_zero (ht : 0 ≤ T) (ha : 0 ≤ a) (hb : a ≤ 1) (hk : Continuous K)
    (hy : Continuous Y) {b : ℝ} (pk : ∀ p, K (X 1 p) = K p + b)
    (py : ∀ p, Y (X 1 p) = Y p) (sy : ∀ p, p.2 ≤ 0 ∨ T ≤ p.2 → Y p = 0) :
    (∫ p in slab T, detStep K Y a p ∂μ) = 0 := by
  let f := fun p => (K (X a (Z a p))-K (Z a p))*Y p
  let g := fun p => (K (Z a (X a p))-K (X a p))*Y p
  have hf : Continuous f := by unfold f X Z; fun_prop
  have hg : Continuous g := by unfold g Z X; fun_prop
  have hf' : Continuous (fun p => f (Z (-a) p)) := by unfold Z; fun_prop
  have hg' : Continuous (fun p => g (X (-a) p)) := by unfold X; fun_prop
  have pg (p : Pt) : g (X 1 p) = g p := by
    have e : X a (X 1 p) = X 1 (X a p) := by simp [X,add_right_comm]
    unfold g
    rw [e, show Z a (X 1 (X a p)) = X 1 (Z a (X a p)) by rfl,pk,pk,py]
    ring
  have sf (p : Pt) (hp : p.2 ≤ 0 ∨ T ≤ p.2) : f p = 0 := by
    unfold f; rw [sy p hp,mul_zero]
  have eq : detStep K Y a = fun p =>
      ((f p - f (Z (-a) p)) - (g p - g (X (-a) p))) / a^2 := by
    funext p
    have hx : X a (X (-a) p) = p := by simp [X]
    have hz : Z a (Z (-a) p) = p := by simp [Z]
    unfold f g detStep
    rw [hx,hz,show Z a (X a p) = X a (Z a p) by rfl]
    ring
  have if' : IntegrableOn (fun p => f p - f (Z (-a) p)) (slab T) μ := on_slab T (hf.sub hf')
  have ig' : IntegrableOn (fun p => g p - g (X (-a) p)) (slab T) μ := on_slab T (hg.sub hg')
  rw [eq,integral_div,integral_sub if' ig',
    integral_sub (on_slab T hf) (on_slab T hf'),integral_sub (on_slab T hg) (on_slab T hg'),
    moveZ ht ha hb hf sf,moveX T a hg pg]
  ring

end
end DiamondDimerizationEntropy.Cylinder
