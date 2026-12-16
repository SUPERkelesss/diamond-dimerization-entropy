module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowRamp.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowJump

/-! First differences of the slow potential. The total variation
bound remains uniform as the regularization radius tends to zero. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N M w l : ℕ} [NeZero L] [NeZero N] [NeZero M] {A v : ℝ}

def vertical (N : ℕ) (f : ZMod M → ℝ) (p : Rect N M) := f p.2

theorem vertical_gap (N : ℕ) [NeZero N] (f g : ZMod M → ℝ) :
    gap (vertical N f) (vertical N g) = gap f g := by
  rw [gap,avg_rect]
  simp only [vertical,Fintype.expect_const,gap]

omit [NeZero M] in
theorem vertical_slide (N : ℕ) (f : ZMod M → ℝ) (h : ℕ) :
    slide (h • north N M) (vertical N f) = vertical N (slide (h:ZMod M) f) := by
  funext p
  simp [slide,north,vertical,nsmul_eq_mul]

theorem ramp_shift (h : ℕ) :
    gap (slide (h:ZMod M) (ramp w A v)) (ramp w A v) ≤
      |v| * h + 4 * (|A| + |v| * M) * (h/(M:ℝ)) := by
  let B := |A| + |v| * M
  have hn : 0 ≤ B := by unfold B; positivity
  have e (p : ZMod M) :
      |ramp w A v (p+(h:ZMod M)) - ramp w A v p| ≤
        |v| * h + 2 * B * (hit M h p + hit w h p) := by
    by_cases a : clear w h p
    · rw [ramp_step w A v a,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _)))
    have s := (abs_sub _ _).trans (add_le_add (ramp_bound w A v (p+(h:ZMod M))) (ramp_bound w A v p))
    change _ ≤ B+B at s
    linarith only [s,mul_le_mul_of_nonneg_left (unclean a) hn,
      mul_nonneg (abs_nonneg v) (Nat.cast_nonneg (α := ℝ) h)]
  refine (expect_le_expect fun p _ => e p).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,expect_add_distrib]
  change _ ≤ |v| * h + 4 * B * _
  linarith only [mul_le_mul_of_nonneg_left (hit_mean (M := M) M h) hn,
    mul_le_mul_of_nonneg_left (hit_mean (M := M) w h) hn]

theorem washed_bound (hl : 0 < l) (w : ℕ) (A v : ℝ) (p : ZMod M) :
    |washed w l A v p| ≤ |A| + |v| *M :=
  running_bound hl _ (ramp_bound w A v) p

theorem washed_budget (hl : 0 < l) (w : ℕ) (A v : ℝ) :
    Budget N (X L N) (Y L N) (2*(|A| + |v| * ↑(L*N)))
      (vertical N (washed w (l*N) A v)) := by
  have p := Nat.mul_pos hl (NeZero.pos N)
  have b : 0 ≤ |A| + |v| * ↑(L*N) := by positivity
  refine ⟨fun z => (washed_bound p w A v z.2).trans (by linarith),?_⟩
  intro z hz
  rcases hz with rfl|rfl
  · simp [gap,slide,X,east,vertical]
    positivity
  let B := |A| + |v| * ↑(L*N)
  have q : 0 ≤ B := b
  have a : gap (slide (Y L N) (vertical N (washed w (l*N) A v)))
      (vertical N (washed w (l*N) A v)) ≤ 2*B/↑(l*N) :=
    expect_le univ_nonempty fun p' _ => running_step p _ (ramp_bound _ _ _) p'.2
  refine (mul_le_mul_of_nonneg_left a (res_pos N).le).trans ?_
  change _ ≤ 2*B
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr p : (0:ℝ) < ↑(l*N)),mul_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hl)) (by positivity)

end
end DiamondDimerizationEntropy.Slow
