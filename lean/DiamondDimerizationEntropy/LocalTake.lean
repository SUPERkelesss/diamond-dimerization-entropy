module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalTake.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalWeights

/-! Conditional averages produce a scalar field with a single divergence defect. Its size is bounded by the perimeter divided by the area. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T t : ℕ} [NeZero N] [NeZero M] {σ : ℕ → Bool}
  {U : Flow (Rect N M)} {w : ZMod M → ℝ} {B δ r : ℝ}

def sectionFlow (w : ZMod M → ℝ) (U : Flow (Rect N M)) : Flow (ZMod N) where
  b k := across w (U.b k)
  j k := across w (U.j k)
  q k := across w (U.q k)

omit [NeZero N] in
theorem section_row (a : Region w) (U : Flow (Rect N M)) (σ : ℕ → Bool) (k : ℕ) (x : ZMod N) :
    (sectionFlow w U).row σ k x = 𝔼 y ∈ sites w, U.row σ k (x,y) :=
  marks_avg a.ne _ _ _ _

omit [NeZero N] in
theorem section_ok (a : Region w) (u : U.Admits σ T) :
    (sectionFlow w U).Admits σ T := by
  intro k hk x
  rw [section_row a]
  exact mean_mem a.ne (fun _ _ => u k hk _)

theorem section_cost (a : Region w) (u : U.Admits σ T) (h : t ≤ T) (g : ℝ) :
    area w*slice N 1 (sectionFlow w U) σ t g ≤ slice N (vertical N w) U σ t g := by
  rw [slice,slice,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (res_pos N).le
  refine sum_le_sum fun k hk => ?_
  rw [avg_rect,expect_comm,mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp only [vertical]
  rw [← a.weigh (fun y => atCost U σ g k (x,y))]
  apply mul_le_mul_of_nonneg_left _ a.pos.le
  rw [Pi.one_apply,one_mul,atCost,section_row a]
  simp only [atCost,expect_sub_distrib,← mul_expect]
  exact sub_le_sub (jensen a.ne (fun y _ => u k ((mem_range.mp hk).trans_le h) (x,y))) le_rfl

omit [NeZero N] in
theorem section_div (U : Flow (Rect N M)) (w : ZMod M → ℝ)
    (u : U.Div (east N M) (north N M) 1 T) {k : ℕ} (hk : k < T) (x) :
    (sectionFlow w U).b k x = (sectionFlow w U).b (k+1) x +
      diff 1 ((sectionFlow w U).j k) x + across w (diff (north N M) (U.q k)) x := by
  simp only [sectionFlow,across,u k hk,one_mul,diff,east,Prod.mk_sub_mk,
    sub_zero,expect_add_distrib,expect_sub_distrib,add_assoc]

omit [NeZero N] in
theorem leakage (a : Region w) {b : Rect N M → ℝ} (h : ∀ p, |b p| ≤ 1) (x) :
    area w * |across w (diff (north N M) b) x| ≤ gap (slide 1 w) w := by
  have e : (𝔼 y, w y * b (x,y-1)) = 𝔼 y, w (y+1)*b (x,y) := by
    rw [← slide_mean 1 (fun y => w y * b (x,y-1))]
    simp
  rw [← abs_of_pos a.pos,← abs_mul,a.across]
  simp only [north,diff,Prod.mk_sub_mk,sub_zero,mul_sub,expect_sub_distrib,e]
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_)
  rw [← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) ((h _).trans (by norm_num))

end
end DiamondDimerizationEntropy.Localize
