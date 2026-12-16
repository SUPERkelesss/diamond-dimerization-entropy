module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalWeights.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalSlice
public import DiamondDimerizationEntropy.LocalOverhead

/-! Area and conditional averages in a selected region of the slow circle. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {M N : ℕ} [NeZero M] [NeZero N] {w : ZMod M → ℝ}

def area (w : ZMod M → ℝ) := 𝔼 y, w y

structure Region (w : ZMod M → ℝ) : Prop where
  bit : Binary w
  pos : 0 < area w

def sites (w : ZMod M → ℝ) := univ.filter fun y => w y = 1

def across (w : ZMod M → ℝ) (b : Rect N M → ℝ) (x : ZMod N) :=
  𝔼 y ∈ sites w, b (x,y)

theorem Region.weigh (a : Region w) (f : ZMod M → ℝ) :
    area w * (𝔼 y ∈ sites w, f y) = 𝔼 y, w y * f y := by
  have e : area w = (↑(sites w).card:ℝ)/M := by
    rw [area,expect_eq_sum_div_card,sites,card_univ,ZMod.card,← sum_boole]
    congr 1
    exact sum_congr rfl fun y _ => by rcases a.bit y with h|h <;> simp [h]
  have p : (0:ℝ) < ↑(sites w).card := by
    have h := a.pos
    rw [e] at h
    simpa only [zero_mul] using (lt_div_iff₀ (res_pos M)).mp h
  rw [e,expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,ZMod.card,div_mul_eq_mul_div,mul_div_cancel₀ _ p.ne']
  congr 1
  rw [sites,sum_filter]
  exact sum_congr rfl fun y _ => by rcases a.bit y with h|h <;> simp [h]

theorem Region.ne (a : Region w) : (sites w).Nonempty := by
  by_contra! h
  have e := a.weigh 1
  simp only [h,expect_empty,mul_zero,Pi.one_apply,mul_one] at e
  exact a.pos.ne e

omit [NeZero N] in
theorem Region.across (a : Region w) (b : Rect N M → ℝ) (x : ZMod N) :
    area w * Localize.across w b x = 𝔼 y, w y * b (x,y) :=
  a.weigh (fun y => b (x,y))

omit [NeZero N] in
theorem Region.bound (a : Region w) {b : Rect N M → ℝ} {C : ℝ}
    (h : ∀ p, |b p| ≤ C) (x) : |Localize.across w b x| ≤ C :=
  (abs_expect_le _ _).trans (expect_le a.ne fun _ _ => h _)

theorem Region.signed (a : Region w) (b : Rect N M → ℝ) (B : ℝ) :
    area w * |(𝔼 x, Localize.across w b x)-B| ≤ deviation w (meanX b) B := by
  unfold Localize.across
  rw [expect_comm]
  have e := abs_expect_le (sites w) (fun y => meanX b y-B)
  rw [expect_sub_distrib,expect_const a.ne] at e
  refine (mul_le_mul_of_nonneg_left e a.pos.le).trans_eq ?_
  exact a.weigh fun y => |meanX b y-B|

theorem Region.small (a : Region w) : area w ≤ 1 :=
  expect_le univ_nonempty fun _ _ => a.bit.le _

theorem Region.perimeter (a : Region w) (m : ℕ) (h : m*gap (slide 1 w) w ≤ area w)
    {r : ℝ} (hr : 0 ≤ r) (K B : ℝ) (b : ZMod M → ℝ) :
    overhead (mask m K B w b) r ≤ 4 * area w * (r*bulkP 0) := by
  refine (mask_overhead a.bit m K B b hr).trans
    (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hr bulk_nonneg))
  unfold area at *
  linarith only [h]

end
end DiamondDimerizationEntropy.Localize
