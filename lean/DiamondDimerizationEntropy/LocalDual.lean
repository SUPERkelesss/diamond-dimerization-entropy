module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalDual.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalScales

/-! Symmetric convolution is self-adjoint. Its error against a test is controlled by the variation of that test. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {m : ℕ} {d w : G → ℝ}

theorem sym_bound (hm : 0 < m) (z : G) {C : ℝ} (h : ∀ p, |w p| ≤ C) (y) :
    |symmetric m z w y| ≤ C := by
  rw [sym_body,abs_le]
  constructor <;> linarith only [abs_le.mp (running_bound hm z h y),
    abs_le.mp (running_bound hm (-z) h y)]

theorem sym_mono (z : G) (h : ∀ p, |d p| ≤ w p) (y) :
    |symmetric m z d y| ≤ symmetric m z w y := by
  have e (x) : |running m x d y| ≤ running m x w y :=
    (abs_expect_le _ _).trans (expect_le_expect fun _ _ => h _)
  rw [sym_body,sym_body,abs_le]
  constructor <;> linarith only [abs_le.mp (e z),abs_le.mp (e (-z))]

variable [Fintype G]

theorem sym_gap (hm : 0 < m) (z : G) (w : G → ℝ) :
    gap (symmetric m z w) w ≤ m*gap (slide z w) w := by
  have e : gap (slide (-z) w) w = gap (slide z w) w := by
    rw [gap_comm,← slide_gap z w (slide (-z) w)]
    rw [show slide z (slide (-z) w) = w by funext p; simp [slide]]
  have p (y) : |symmetric m z w y-w y| ≤
      (|running m z w y-w y|+|running m (-z) w y-w y|)/2 := by
    rw [sym_body,abs_le]
    constructor <;> linarith only [le_abs_self (running m z w y-w y),neg_le_abs (running m z w y-w y),
      le_abs_self (running m (-z) w y-w y),neg_le_abs (running m (-z) w y-w y)]
  refine (expect_le_expect fun y _ => p y).trans ?_
  rw [← expect_div,expect_add_distrib]
  have b := running_gap hm (-z) w
  rw [e] at b
  have c := running_gap hm z w
  unfold gap at *
  linarith only [b,c]

theorem sym_adjoint (m : ℕ) (z : G) (f b : G → ℝ) :
    dot f (symmetric m z b) = dot (symmetric m z f) b :=
  even_gain m z ⟨fun _ => b,0,0⟩ f

theorem sym_test (hm : 0 < m) (z : G) (w : G → ℝ) {b : G → ℝ} (h : ∀ p, |b p| ≤ 1) :
    |dot w (symmetric m z b) - dot w b| ≤ m*gap (slide z w) w := by
  rw [sym_adjoint,dot,dot,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (le_trans ?_ (sym_gap hm z w))
  refine expect_le_expect fun p _ => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h p)

theorem sym_test_two (hm : 0 < m) (z : G) (w : G → ℝ) {b : G → ℝ} (h : ∀ p, |b p| ≤ 2) :
    |dot w (symmetric m z b) - dot w b| ≤ 2*m*gap (slide z w) w := by
  rw [sym_adjoint,dot,dot,← expect_sub_distrib,mul_assoc]
  refine (abs_expect_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sym_gap hm z w) (by norm_num : (0:ℝ) ≤ 2)))
  rw [gap,mul_expect]
  refine expect_le_expect fun p _ => ?_
  rw [← sub_mul,abs_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (h p) (abs_nonneg _)

variable {N M : ℕ} [NeZero N]

omit [NeZero N] in
theorem sym_vertical (m : ℕ) (b : Rect N M → ℝ) (x : ZMod N) (y) :
    symmetric m (north N M) b (x,y) = symmetric m 1 (fun t => b (x,t)) y := by
  simp [sym_body,running,north]

theorem sym_mean (m : ℕ) (b : Rect N M → ℝ) (y) :
    meanX (symmetric m (north N M) b) y = symmetric m 1 (meanX b) y := by
  simp only [meanX,sym_vertical]
  simp only [meanX,sym_body,running,← expect_div,expect_add_distrib]
  congr 2 <;> rw [expect_comm]

end
end DiamondDimerizationEntropy.Localize
