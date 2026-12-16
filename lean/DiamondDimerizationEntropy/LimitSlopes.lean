module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LimitSlopes.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.CornerScaling
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Ring

/-! Coordinate estimates survive factorial blow-up and imply the ray continuity
needed for positive homogeneity of the limiting corner. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LimitSlopes
open CornerScaling Filter Set
noncomputable section

def profile (H : Height) (x : ℝ) := limitHeight H x 1

def Horizontal (H : Height) : Prop :=
  ∀ z, 0 ≤ z → ∀ x y, x ≤ y → 0 ≤ H y z - H x z ∧ H y z - H x z ≤ y-x

def Vertical (H : Height) : Prop :=
  ∀ x z t, 0 ≤ z → 0 ≤ t → |H x z - H x t| ≤ |z-t|

variable {H U : Height}

theorem ray (hs : Horizontal H) (hz : Vertical H) : RayContinuous H := by
  intro x z h
  have hor (p q t : ℝ) (ht : 0 ≤ t) : |H p t - H q t| ≤ |p-q| := by
    rcases le_total p q with hp|hq
    · obtain ⟨lo,hi⟩ := hs t ht p q hp
      rw [abs_sub_comm, abs_sub_comm p, abs_of_nonneg lo, abs_of_nonneg (sub_nonneg.mpr hp)]
      linarith
    · obtain ⟨lo,hi⟩ := hs t ht q p hq
      rw [abs_of_nonneg lo, abs_of_nonneg (sub_nonneg.mpr hq)]
      linarith
  apply LipschitzOnWith.continuousOn (K := ⟨|x|+|z|, by positivity⟩)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  have ha' := mul_nonneg (le_of_lt ha) h
  have hb' := mul_nonneg (le_of_lt hb) h
  rw [Real.dist_eq, Real.dist_eq]
  calc
    _ ≤ |H (a*x) (a*z) - H (b*x) (a*z)| + |H (b*x) (a*z) - H (b*x) (b*z)| :=
      abs_sub_le _ _ _
    _ ≤ |a*x-b*x| + |a*z-b*z| := add_le_add (hor _ _ _ ha') (hz _ _ _ ha' hb')
    _ = (|x|+|z|)*|a-b| := by rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]; ring

theorem horizontal (hc : Converges H U) (hs : Horizontal H) : Horizontal U := by
  intro z hz x y hxy
  have ht := (hc y z hz).sub (hc x z hz)
  have h (n : ℕ) :
      0 ≤ dilation H n.factorial y z - dilation H n.factorial x z ∧
      dilation H n.factorial y z - dilation H n.factorial x z ≤ y-x := by
    have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    obtain ⟨lo,hi⟩ := hs (z/n.factorial) (by positivity) _ _
      (div_le_div_of_nonneg_right hxy hp.le)
    unfold dilation
    rw [← mul_sub]
    refine ⟨mul_nonneg hp.le lo, (mul_le_mul_of_nonneg_left hi hp.le).trans ?_⟩
    rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  exact ⟨ge_of_tendsto ht (.of_forall fun n => (h n).1),
    le_of_tendsto ht (.of_forall fun n => (h n).2)⟩

theorem vertical (hc : Converges H U) (hz : Vertical H) : Vertical U := by
  intro x z t hzt htt
  apply le_of_tendsto ((hc x z hzt).sub (hc x t htt)).abs
  filter_upwards with n
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold dilation
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left
    (hz _ _ _ (div_nonneg hzt hp.le) (div_nonneg htt hp.le)) hp.le).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']

theorem limit_ray (hc : Converges H U) (hs : Horizontal H) (hz : Vertical H) :
    RayContinuous U := ray (horizontal hc hs) (vertical hc hz)

theorem profile_formula (hd : Decreasing H) (hb : LocalCorner H) (hs : Horizontal H)
    (hz : Vertical H) (s z : ℝ) (hp : 0 < z) :
    limitHeight H s z = z * profile H (s/z) := by
  have hc := convergence hd hb
  simpa only [mul_div_cancel₀ _ hp.ne', mul_one, profile] using
    homogeneous hd hc (limit_ray hc hs hz) (s/z) 1 zero_le_one z hp

end
end DiamondDimerizationEntropy.LimitSlopes
