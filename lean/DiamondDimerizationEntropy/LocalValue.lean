module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalValue.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalWork
public import DiamondDimerizationEntropy.LocalPaste

/-! Local comparison in macroscopic units. The penalty on each patch
is the entropy loss minus the signed work of the transverse current.
The layer sum beyond the splice cancels exactly. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [Fintype G]

def atCost (U : Flow G) (σ : ℕ → Bool) (g : ℝ) (k : ℕ) (p : G) :=
  charge (U.row σ k p) - g*U.q k p

def slice (N : ℕ) (w : G → ℝ) (U : Flow G) (σ : ℕ → Bool) (t : ℕ) (g : ℝ) :=
  (∑ k ∈ range t, 𝔼 p, w p * atCost U σ g k p)/N

theorem net_truncate {t T : ℕ} (ht : t ≤ T) (N : ℕ) (U : Flow G) (σ : ℕ → Bool)
    (f : G → ℝ) :
    net N U σ T f = net N U σ t f - (∑ k ∈ Ico t T, 𝔼 p, charge (U.row σ k p))/N := by
  rw [net,net,energy,energy,← sum_range_add_sum_Ico _ ht,add_div,sub_add_eq_sub_sub]

theorem slice_const (N : ℕ) (V : Flow G) (σ : ℕ → Bool) (t : ℕ) (g : ℝ) :
    slice N 1 V σ t g = energy V σ t / N - g*(∑ k ∈ range t, 𝔼 x, V.q k x)/N := by
  simp only [slice,Pi.one_apply,one_mul,atCost,expect_sub_distrib,sum_sub_distrib,
    ← mul_expect,← mul_sum,sub_div,energy]

variable {N M T t : ℕ} {U : Flow (ZMod M)} {V : Flow (ZMod N)} {χ : ZMod M → ℝ}
  {σ : ℕ → Bool} {B δ ε r : ℝ}
variable {α β g : ℝ} {f : ZMod M → ℝ} [NeZero N] [NeZero M]

namespace Patch
variable (a : Patch σ T t B α β ε U V χ)
include a

theorem net_tail :
    net N (insertFlow U V χ t B) σ T (vertical N f) - net N U σ T f =
      net N (insertFlow U V χ t B) σ t (vertical N f) - net N U σ t f := by
  have e : (∑ k ∈ Ico t T, 𝔼 p, charge ((insertFlow U V χ t B).row σ k p)) =
      (∑ k ∈ Ico t T, 𝔼 p, charge (U.row σ k p)) := by
    refine sum_congr rfl fun k hk => ?_
    rw [avg_rect]
    simp only [insert_tail (mem_Ico.mp hk).1,Fintype.expect_const]
  rw [net_truncate a.height,net_truncate a.height N U σ f,e,sub_sub_sub_cancel_right]

theorem cost_step {k : ℕ} (hk : k < t) (g : ℝ) :
    (𝔼 p, charge ((insertFlow U V χ t B).row σ k p)) -
      (𝔼 y, charge (U.row σ k y)) + (𝔼 y, χ y*atCost U σ g k y) ≤
    (𝔼 p : Rect N M, χ p.2*(g*(V.q k p.1-U.q k p.2))) +
      (𝔼 y, χ y) * (𝔼 x, atCost V σ g k x) + overhead χ ε := by
  rw [avg_rect,avg_rect,expect_mul,overhead,
    ← expect_sub_distrib,← expect_add_distrib,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  rw [mul_expect,← Fintype.expect_const (ι := ZMod N) (charge (U.row σ k y)),
    ← Fintype.expect_const (ι := ZMod N) (χ y*atCost U σ g k y),
    ← Fintype.expect_const (ι := ZMod N) (fee χ ε y),
    ← expect_sub_distrib,← expect_add_distrib,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  unfold atCost
  linarith only [a.fee_bound hk (x,y)]

theorem value (ff : AffineOn f χ (g/N)) :
    net N U σ T f + slice N χ U σ t g ≤ net N (insertFlow U V χ t B) σ T (vertical N f) +
      (𝔼 y, χ y)*slice N 1 V σ t g + t*(overhead χ ε)/N := by
  have w := work_gain (a.slow.cut a.height).div a.trial.div a.top ff
  have s := sum_le_sum (s := range t) fun k hk => a.cost_step (mem_range.mp hk) g
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at s
  have h := div_le_div_of_nonneg_right s (res_pos N).le
  have e : (∑ k ∈ range t, 𝔼 p : Rect N M, χ p.2*(g*(V.q k p.1-U.q k p.2))) / N =
      gain (insertFlow U V χ t B) (vertical N f) - gain U f := by
    rw [w,sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [expect_div]
    exact expect_congr rfl fun p _ => by ring
  simp only [add_div,sub_div] at h
  rw [e] at h
  have t' := a.net_tail (f := f)
  simp only [net,energy] at t'
  simp only [slice,Pi.one_apply,one_mul,net,energy]
  simp only [div_eq_mul_inv] at h t' ⊢
  linarith only [h,t']

end Patch

end
end DiamondDimerizationEntropy.Localize
