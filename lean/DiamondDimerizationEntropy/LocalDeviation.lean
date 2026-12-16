module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalDeviation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalCoarse

/-! A localized trace estimate from block data, by testing the smoothed trace with its sign on the chosen region. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {M m : ℕ} [NeZero M] {w b b' : ZMod M → ℝ} {B δ : ℝ}

theorem deviation_shift (a : Binary w) (B : ℝ) (h : ∀ y, |b y-b' y| ≤ δ) :
    deviation w b B ≤ deviation w b' B + area w*δ := by
  rw [deviation,deviation,area,expect_mul,← expect_add_distrib]
  refine expect_le_expect fun y _ => ?_
  rw [← mul_add,add_comm (|b' y-B|)]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ (b' y) _).trans
    (add_le_add (h _) le_rfl)) (a.pos y)

theorem dual_sign (a : Binary w) (b : ZMod M → ℝ) (B : ℝ) :
    ∃ d, (∀ p, |d p| ≤ w p) ∧ deviation w b B = dot d (fun y => b y-B) := by
  refine ⟨fun y => if 0 ≤ b y-B then w y else -w y,fun y => ?_,?_⟩
  · dsimp only
    split <;> simp [abs_of_nonneg (a.pos y)]
  refine expect_congr rfl fun y _ => ?_
  dsimp only
  split
  · next h => rw [abs_of_nonneg h]
  next h => rw [abs_of_neg (not_le.mp h),mul_neg,neg_mul]

omit [NeZero M] in
theorem sym_center (hm : 0 < m) (b : ZMod M → ℝ) (B : ℝ) :
    (fun y => symmetric m 1 b y-B) = symmetric m 1 (fun y => b y-B) := by
  funext y
  simp only [sym_body,running,expect_sub_distrib,expect_const (nonempty_range_iff.mpr hm.ne')]
  ring

theorem sym_deviation (a : Binary w) (hm : 0 < m) (h : ∀ p, |b' p-B| ≤ 2)
    (bound : ∀ f, (∀ p, |f p| ≤ 1) → |dot (symmetric m 1 f) (b-b')| ≤ δ) :
    deviation w (symmetric m 1 b) B ≤ deviation w b' B + δ + 2*m*gap (slide 1 w) w := by
  obtain ⟨d,hd,e⟩ := dual_sign a (symmetric m 1 b) B
  rw [e,sym_center hm,sym_adjoint]
  have p := le_of_abs_le (bound d fun y => (hd y).trans (a.le y))
  have q := le_of_abs_le (sym_test_two hm 1 w (b := fun y => |b' y-B|)
    (fun y => by rw [abs_abs]; exact h y))
  rw [sym_adjoint] at q
  have u : dot (symmetric m 1 d) (fun y => b y-B) - dot (symmetric m 1 d) (b-b') ≤
      dot (symmetric m 1 w) (fun y => |b' y-B|) := by
    rw [dot,dot,dot,← expect_sub_distrib]
    refine expect_le_expect fun y _ => ?_
    rw [Pi.sub_apply,← mul_sub,sub_sub_sub_cancel_left]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (sym_mono _ hd _) (abs_nonneg _)
  change _ ≤ dot w (fun y => |b' y-B|) + _ + _
  linarith only [p,q,u]

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem coarse_deviation {b : Space L N → ℝ} {w : ZMod (L*N) → ℝ}
    (a : Binary w) (hm : 0 < m) (h : ∀ p, |b p| ≤ 1) (hb : |B| ≤ 1) :
    deviation w (symmetric m 1 (meanX b)) B ≤ deviation w (coarse b) B +
      N*(4/(m:ℝ)) + 2*m*gap (slide 1 w) w :=
  sym_deviation a hm (fun y => (abs_sub _ _).trans
    ((add_le_add (coarse_bound h y) hb).trans_eq (by norm_num))) fun _ => block_error h hm

end
end DiamondDimerizationEntropy.Localize
