module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalMaskLoss.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalMask

/-! Integrated loss of the fourth power cutoff and the pointwise
test guaranteeing that its divergence correction fits in the
available slack. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {M m : ℕ} {w b : ZMod M → ℝ} {K B : ℝ}

def deviation {G : Type} [Fintype G] (w b : G → ℝ) (B : ℝ) :=
  𝔼 y, w y * |b y-B|

theorem level_loss (a : Binary w) (hm : 0 < m) (k : 0 ≤ K) (b : ZMod M → ℝ) (B : ℝ) (y) :
    |level m K B w b y - w y| ≤ |running m 1 w y - w y| + K*(w y * |b y-B|) := by
  have d := level_nonneg a m K B b y
  have u := level_le a hm K B b y
  have v : 0 ≤ running m 1 w y := expect_nonneg fun _ _ => a.pos _
  have z : running m 1 w y ≤ 1 := expect_le (nonempty_range_iff.mpr hm.ne') fun _ _ => a.le _
  rcases a y with h|h
  · rw [h,zero_mul,mul_zero,add_zero,sub_zero,sub_zero,abs_of_nonneg d,abs_of_nonneg v]
    exact min_le_left _ _
  rw [h,one_mul,abs_of_nonpos (sub_nonpos.mpr u),abs_of_nonpos (sub_nonpos.mpr z)]
  unfold level gate
  rw [min_def]
  split
  · linarith only [mul_nonneg k (abs_nonneg (b y-B))]
  linarith only [z,le_max_left (1-K*|b y-B|) 0]

theorem mask_loss [NeZero M] (a : Binary w) (hm : 0 < m) (k : 0 ≤ K)
    (b : ZMod M → ℝ) (B : ℝ) :
    gap (mask m K B w b) w ≤ 4*(m*gap (slide 1 w) w + K*deviation w b B) := by
  have e (p) : |mask m K B w b p - w p| ≤
      4*(|running m 1 w p - w p| + K*(w p*|b p-B|)) := by
    have s : w p ^ 4 = w p := by rcases a p with h|h <;> simp [h]
    have q := power_diff (level_nonneg a m K B b p) (a.pos p)
    rw [s] at q
    have l := pow_le_one₀ (le_max_of_le_right (a.pos p))
      (max_le (level_le a hm K B b p) (a.le p)) (n := 3)
    refine q.trans (mul_le_mul ?_ (level_loss a hm k b B p) (abs_nonneg _) (by norm_num))
    linarith only [l]
  refine (expect_le_expect fun p _ => e p).trans ?_
  rw [← mul_expect,expect_add_distrib,← mul_expect]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (running_gap hm 1 w) _) (by norm_num)

variable {A N H T : ℕ} [NeZero N] {r : ℝ} {U : Flow (ZMod M)}

theorem mask_fits (a : Binary w) (p : 0 < A) (k : 2 ≤ K) (ha : 2*K ≤ A)
    (margin : 16 ≤ K*r^2) (s : 1024*H*K ≤ A*r^2)
    (grad : ∀ y, |U.b (H*N) (y+1)-U.b (H*N) y| ≤ 2/↑(A^4*N)) (B : ℝ) :
    Fits (mask (A^4*N) K B w (U.b (H*N))) U (H*N) B (r/(A:ℝ)^12) r r := by
  have hm := Nat.mul_pos (pow_pos p 4) (NeZero.pos N)
  refine ⟨fun _ => pow_nonneg (level_nonneg a _ _ _ _ _) _,fun y =>
    pow_le_one₀ (level_nonneg a _ _ _ _ _) (level_le a hm _ _ _ _),?_⟩
  intro y
  have q := level_step a hm k grad B y
  rw [Nat.cast_mul,Nat.cast_pow] at q
  rw [Nat.cast_mul]
  exact cutoff_budget (by exact_mod_cast p : 1 ≤ (A:ℝ)) (by exact_mod_cast NeZero.pos N)
    (Nat.cast_nonneg H) ha (level_nonneg a _ _ _ _ _) (level_le a hm _ _ _ _)
    (level_nonneg a _ _ _ _ _) q (by linarith only [s]) (level_near a k margin _)

end
end DiamondDimerizationEntropy.Localize
