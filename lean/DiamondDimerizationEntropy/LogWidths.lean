module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogWidths.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith

/-! A compact comparison region and thresholds for a locally uniform
limit. Taking the maximum on a larger ball controls a whole neighborhood
of the frontier even if the maximum error is zero. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogWidths
open Set Filter Topology LogGeometry Metric
noncomputable section

theorem widths {U : ℕ → P → ℝ} {V W : P → ℝ}
    (cu : ∀ n, Continuous (U n)) (cv : Continuous V) (_cw : Continuous W)
    (hw : HasCompactSupport W) (lim : TendstoLocallyUniformly U V atTop) :
    ∃ K : Set P, IsCompact K ∧ Function.support W ⊆ K ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧
        (∀ n, ∀ x ∈ frontier K, ∀ᶠ y in 𝓝 x, |(V+W) y-U n y| ≤ ε n) ∧
        (∀ x : P, ∀ᶠ n in atTop, (x ∈ K ∧ ε n < |(V+W) x-U n x|) ↔ W x ≠ 0) := by
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport W) from hw).isBounded.subset_ball (0:P)
  let R := max r 0
  let K := closedBall (0:P) R
  let L := closedBall (0:P) (R+1)
  have hsub : Function.support W ⊆ K :=
    (subset_tsupport W).trans (hr.trans ((ball_subset_ball (le_max_left r 0)).trans
      ball_subset_closedBall))
  have hkl : K ⊆ L := closedBall_subset_closedBall (by linarith : R ≤ R+1)
  have compact : IsCompact L := isCompact_closedBall _ _
  have ne : L.Nonempty := ⟨0,mem_closedBall_self (by linarith [show 0 ≤ R from le_max_right _ _])⟩
  have maxes (n : ℕ) : ∃ y ∈ L, ∀ x ∈ L, |V x-U n x| ≤ |V y-U n y| := by
    obtain ⟨y,hy,hmax⟩ := compact.exists_isMaxOn ne (cv.sub (cu n)).abs.continuousOn
    exact ⟨y,hy,fun _ hx => hmax hx⟩
  choose y hy hmax using maxes
  let ε := fun n => |V (y n)-U n (y n)|
  refine ⟨K,isCompact_closedBall _ _,hsub,ε,fun _ => abs_nonneg _,?_,?_⟩
  · intro n x hx
    have dist_eq : dist x 0 = R := frontier_closedBall_subset_sphere hx
    have out : x ∉ tsupport W := by
      intro h
      have hd := mem_ball.mp (hr h)
      linarith [show r ≤ R from le_max_left _ _]
    have inside : x ∈ ball (0:P) (R+1) := mem_ball.mpr (by linarith)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out,
      isOpen_ball.eventually_mem inside] with z hz hzl
    rw [Pi.add_apply,hz,Pi.zero_apply,add_zero]
    exact hmax n z (ball_subset_closedBall hzl)
  · intro x
    by_cases hx : W x = 0
    · filter_upwards with n
      simp only [hx,Pi.add_apply,add_zero,ne_eq,not_true_eq_false,iff_false]
      exact fun h => h.2.not_ge (hmax n x (hkl h.1))
    have hl := tendstoLocallyUniformly_iff_forall_isCompact.mp lim L compact
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (|W x|/2) (half_pos (abs_pos.mpr hx))]
      with n hn
    have hxk := hsub (show x ∈ Function.support W from hx)
    have hε : ε n < |W x|/2 := by simpa [Real.dist_eq,ε] using hn _ (hy n)
    have he : |V x-U n x| ≤ ε n := hmax n x (hkl hxk)
    have ht := abs_sub ((V+W) x-U n x) (V x-U n x)
    rw [show (V+W) x-U n x-(V x-U n x) = W x by simp] at ht
    exact iff_of_true ⟨hxk,by linarith⟩ hx

end
end DiamondDimerizationEntropy.LogWidths
