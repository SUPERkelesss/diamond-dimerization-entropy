module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogMin.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Ring

/-! Lattice operations on logarithmic gradients. At a contact point a
differentiable minimum has the derivative of either touching branch. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogMin
open MeasureTheory LogGeometry SlabIntegral Filter Metric Real
noncomputable section

variable {U V : P → ℝ} {d e : LogGeometry.Field}

theorem neg (h : IsGradient U d) : IsGradient (-U) (-d) := by
  filter_upwards [h] with x hx
  simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  rw [mul_neg, show exp x.2 * (x.1 * -(d x).1 - -(d x).2) =
    -(exp x.2 * (x.1 * (d x).1 - (d x).2)) by ring]
  exact ⟨hx.1.neg,hx.2.neg⟩

theorem sub (h : IsGradient U d) (g : IsGradient V e) : IsGradient (U-V) (d-e) := by
  filter_upwards [h,g] with x hx gx
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
  rw [mul_sub, show exp x.2 * (x.1 * ((d x).1-(e x).1) - ((d x).2-(e x).2)) =
    exp x.2 * (x.1*(d x).1-(d x).2) - exp x.2 * (x.1*(e x).1-(e x).2) by ring]
  exact ⟨hx.1.sub gx.1,hx.2.sub gx.2⟩

theorem ae_diff (h : LocallyLipschitz U) : ∀ᵐ x ∂μ, DifferentiableAt ℝ U x := by
  have hb (n : ℕ) : ∀ᵐ x ∂μ, x ∈ closedBall (0:P) n →
      DifferentiableWithinAt ℝ U (closedBall (0:P) n) x := by
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0:P) (n:ℝ)) h.locallyLipschitzOn
    exact hK.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.mpr hb] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
  have hm := isOpen_ball.mem_nhds (show x ∈ ball (0:P) n from hn)
  exact (hx n (ball_subset_closedBall (mem_of_mem_nhds hm))).differentiableAt
    (mem_of_superset hm ball_subset_closedBall)

private theorem touch {f g : ℝ → ℝ} {x a : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g a x) (hle : ∀ y, f y ≤ g y) (he : f x = g x) : HasDerivAt f a x := by
  have h : IsLocalMax (f - g) x := Eventually.of_forall fun y => by
    change f y - g y ≤ f x - g x
    rw [he, sub_self]
    exact sub_nonpos.mpr (hle y)
  have eq := sub_eq_zero.mp (h.hasDerivAt_eq_zero (hf.hasDerivAt.sub hg))
  exact eq ▸ hf.hasDerivAt

theorem minimum (hU : LocallyLipschitz U) (hV : LocallyLipschitz V)
    (hd : IsGradient U d) (he : IsGradient V e) :
    LocallyLipschitz (fun x => min (U x) (V x)) ∧
    IsGradient (fun x => min (U x) (V x)) (fun x => if U x ≤ V x then d x else e x) := by
  refine ⟨hU.min hV, ?_⟩
  filter_upwards [hd,he,ae_diff (hU.min hV)] with x hx hy hm
  have h1 := hm.comp (𝕜 := ℝ) x.1
    (show DifferentiableAt ℝ (fun s => (s,x.2)) x.1 from
      differentiableAt_id.prodMk (differentiableAt_const _))
  have h2 := hm.comp (𝕜 := ℝ) x.2
    (show DifferentiableAt ℝ (fun l => (x.1,l)) x.2 from
      (differentiableAt_const _).prodMk differentiableAt_id)
  by_cases h : U x ≤ V x
  · rw [ite_eq_left h]
    exact ⟨touch h1 hx.1 (fun _ => min_le_left _ _) (min_eq_left h),
      touch h2 hx.2 (fun _ => min_le_left _ _) (min_eq_left h)⟩
  · rw [ite_eq_right h]
    exact ⟨touch h1 hy.1 (fun _ => min_le_right _ _) (min_eq_right (le_of_not_ge h)),
      touch h2 hy.2 (fun _ => min_le_right _ _) (min_eq_right (le_of_not_ge h))⟩

theorem maximum (hU : LocallyLipschitz U) (hV : LocallyLipschitz V)
    (hd : IsGradient U d) (he : IsGradient V e) :
    LocallyLipschitz (fun x => max (U x) (V x)) ∧
    IsGradient (fun x => max (U x) (V x)) (fun x => if V x ≤ U x then d x else e x) := by
  refine ⟨hU.max hV, ?_⟩
  have h := neg (minimum hU.neg hV.neg (neg hd) (neg he)).2
  have hm (a b : ℝ) : -min (-a) (-b) = max a b := by
    rcases le_total a b with hab | hab
    · rw [min_eq_right (neg_le_neg hab), max_eq_right hab, neg_neg]
    · rw [min_eq_left (neg_le_neg hab), max_eq_left hab, neg_neg]
  have hn (A : Prop) [Decidable A] (p q : P) : -(if A then -p else -q) =
      if A then p else q := by split <;> simp
  simpa only [Pi.neg_def, hm, neg_le_neg_iff, hn] using h

end
end DiamondDimerizationEntropy.LogMin
