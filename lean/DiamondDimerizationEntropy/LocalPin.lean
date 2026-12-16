module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalPin.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalBudget

/-! The slow penalty controls the mean error. A trial tracked in local L¹ pays only its own fast penalty, up to the tracking error. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L] {w : ZMod (L*N) → ℝ}
  {B D α δ : ℝ} {b : Space L N → ℝ} {q : Penalty (ZMod N)}

theorem pin_cost (a : Region w) (z : Tiled N w) (B : ℝ) (b : Space L N → ℝ) :
    (pin a z B).cost b = 𝔼 y, w y*(coarse b y-B)^2 := by
  have e : project (part (L := L) N) (fun _ => B) = fun _ => B :=
    ByCell.project fun _ _ _ => rfl
  simp only [pin,fit,e]
  simp only [project_profile]
  rw [avg_rect]
  simp only [vertical,part,Fintype.expect_const,coarse]

theorem pin_nn (a : Region w) (z : Tiled N w) (B : ℝ) (b : Space L N → ℝ) :
    0 ≤ (pin a z B).cost b := by
  rw [pin_cost]
  exact expect_nonneg fun _ _ => mul_nonneg (a.bit.pos _) (sq_nonneg _)

theorem pin_controls (a : Region w) (z : Tiled N w) (B : ℝ) (b : Space L N → ℝ) (δ : ℝ) :
    2*δ*deviation w (coarse b) B ≤ (pin a z B).cost b + area w*δ^2 := by
  rw [pin_cost,deviation,area,expect_mul,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  have e := mul_nonneg (a.bit.pos y) (sq_nonneg (|coarse b y-B|-δ))
  rw [sub_sq,sq_abs] at e
  linarith only [e]

theorem pin_dot (a : Region w) (z : Tiled N w) (b : Space L N → ℝ) {v : ZMod N → ℝ}
    (e : (𝔼 x, v x) = B) :
    (pin a z B).cost b =
      𝔼 x, 𝔼 y, w y * (coarse b y-B) * (b (x,y)-v x) := by
  let f (p : Space L N) := w p.2 * (coarse b p.2-B)
  have g : ByCell (part N) f := by
    intro p t h
    have ew : w p.2 = w t.2 := z _ _ h
    have ei : band N p.2 = band N t.2 := h
    simp only [f,ew,coarse,ei]
  have t := g.dot b
  rw [dot,dot,avg_rect,avg_rect] at t
  simp only [f,project_profile,part,Fintype.expect_const,← mul_expect] at t
  rw [pin_cost,expect_comm]
  simp only [mul_sub,expect_sub_distrib,← mul_expect,e]
  simp only [mul_sub (w _) _ _] at t
  unfold coarse at *
  rw [← t,← expect_sub_distrib]
  exact expect_congr rfl fun y _ => by ring

theorem pin_small (a : Region w) (z : Tiled N w) (hb : |B| ≤ 1/4) (h : half b)
    {v : ZMod N → ℝ} (e : (𝔼 x, v x) = B) (d : tracks w b v δ) :
    (pin a z B).cost b ≤ 2*(area w*δ) := by
  rw [pin_dot a z b e]
  refine expect_le univ_nonempty fun x _ => le_trans ?_ (mul_le_mul_of_nonneg_left (d x) (by norm_num : (0:ℝ) ≤ 2))
  rw [deviation,mul_expect]
  refine expect_le_expect fun y _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (a.bit.pos _)]
  have u : |coarse b y - B| ≤ 2 := (abs_sub _ _).trans
    ((add_le_add (coarse_bound h y) hb).trans (by norm_num))
  rw [← mul_assoc,mul_comm (2:ℝ) (w y)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (a.bit.pos y)) (abs_nonneg _)

theorem both_small (a : Region w) (z : Tiled N w) (hb : |B| ≤ 1/4) (ha : 0 ≤ α)
    (k : Tame q D) (h : half b) {v : ZMod N → ℝ} (e : (𝔼 x, v x) = B) (d : tracks w b v δ) :
    (both a z B ha q).cost b ≤ area w*(q.cost v + (2*α+D)*δ) := by
  have p := pin_small a z hb h e d
  have l := k.close (a.bound h) (d.across_bound a)
  change α * (pin a z B).cost b + area w * q.cost (across w b) ≤ _
  linarith only [mul_le_mul_of_nonneg_left p ha,mul_le_mul_of_nonneg_left l a.pos.le]

end
end DiamondDimerizationEntropy.Localize
