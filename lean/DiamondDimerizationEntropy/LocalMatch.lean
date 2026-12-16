module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalMatch.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalRead

/-! The inserted current matches the trial in mean absolute error on the binary region, uniformly in the fast coordinate. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T t : ℕ} {U : Flow (ZMod M)} {V : Flow (ZMod N)} {χ : ZMod M → ℝ}
  {σ : ℕ → Bool} {B δ ε r : ℝ}
variable {α β K : ℝ} {m : ℕ} {w b : ZMod M → ℝ}

theorem mask_step (a : Binary w) (hm : 0 < m) (k : 2 ≤ K)
    (h : ∀ y, |b (y+1)-b y| ≤ 2/m) (B : ℝ) (p) :
    |diff 1 (mask m K B w b) p| ≤ 4*(2*K/m) := by
  have e := power_diff (level_nonneg a m K B b p) (level_nonneg a m K B b (p-1))
  have l := pow_le_one₀ (le_max_of_le_left (level_nonneg a m K B b p))
    (max_le (level_le a hm K B b p) (level_le a hm K B b (p-1))) (n := 3)
  exact e.trans (mul_le_mul (by linarith only [l]) (level_step a hm k h B p)
    (abs_nonneg _) (by norm_num))

theorem Patch.point (a : Patch σ T t B α β ε U V χ)
    (e : ∀ y, t*|diff 1 χ y| ≤ δ) (x : ZMod N) (y : ZMod M) :
    |(insertFlow U V χ t B).b 0 (x,y)-V.b 0 x| ≤
      2*|χ y-1| + |U.b t y-B| + δ := by
  have d := correct_bound a.slow.ok a.trial.ok a.height χ 0 (x,y)
  have i := d.trans (e y)
  have j : |(1-χ y)*(U.b 0 y-V.b 0 x)| ≤ 2*|χ y-1| := by
    rw [abs_mul,abs_sub_comm (χ y)]
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (a.slow.base y) (a.trial.base x)).trans_eq (by norm_num))) (abs_nonneg _)
  have k : |χ y*(U.b t y-B)| ≤ |U.b t y-B| := by
    rw [abs_mul,abs_of_nonneg (a.fits.pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (a.fits.le _)
  rw [insert_b (Nat.zero_le _)]
  dsimp only
  rw [show ((1-χ y)*U.b 0 y + χ y*V.b 0 x) +
      (χ y*(U.b t y-B) + correct U V χ t 0 (x,y)) - V.b 0 x =
    (1-χ y)*(U.b 0 y-V.b 0 x)+χ y*(U.b t y-B)+correct U V χ t 0 (x,y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add j k)) i)

variable [NeZero M]

theorem Patch.matching (a : Patch σ T t B α β ε U V χ) (z : Binary w)
    (e : ∀ y, t*|diff 1 χ y| ≤ δ) (x : ZMod N) :
    deviation w (fun y => (insertFlow U V χ t B).b 0 (x,y)) (V.b 0 x) ≤
      2*gap χ w + deviation w (U.b t) B + area w*δ := by
  rw [gap,mul_expect,deviation,deviation,area,expect_mul,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  rcases z y with h|h
  · simp [h]
  rw [h,one_mul,one_mul,one_mul]
  exact a.point e x y

end
end DiamondDimerizationEntropy.Localize
