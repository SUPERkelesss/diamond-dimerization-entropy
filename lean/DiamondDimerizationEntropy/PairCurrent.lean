module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairCurrent.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairSignedMean
public import DiamondDimerizationEntropy.PairShell
public import DiamondDimerizationEntropy.PairCompare
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail Finset
noncomputable section

def net (D : Finset Cell) (z : Pair) :=
  ∑ x ∈ D, (flow z.x (x,3) - flow z.y (x,3))

private theorem extra (m : ℕ) (f : Cell → ℝ) (b : ∀ x, |f x| ≤ 1) :
    |(∑ x ∈ vertical diamond (cube 0 m), f x) - ∑ x ∈ cube 0 m, f x| ≤
      ((cube 0 (m+1)).card : ℝ) - (cube 0 m).card := by
  have sub := vertical_sub diamond (cube 0 m)
  rw [← sum_sdiff_eq_sub sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => b x).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub,
    Nat.cast_sub (card_le_card sub)]
  exact sub_le_sub (Nat.cast_le.mpr (card_le_card (vertical_box diamond m))) le_rfl

theorem current_lower (m n : ℕ) (hn : 0 < n) {z : Pair} (g : Good diamond (cube 0 m) z)
    {a : ℝ} (ha : 0 ≤ a) :
    2*a*net (cube 0 m) z ≤
      (∑ x ∈ cube 0 m, traceFlux (cube 0 m) (g.routing diamond (cube 0 m)) n x) +
      8*a^2*(cube 0 m).card + ((2+16*n)*a+1)*(((cube 0 (m+1)).card:ℝ)-(cube 0 m).card) := by
  let D := cube (0:Cell) m
  let r := g.routing diamond D
  let A := avg (turn diamond D r) (rise z.level) n
  let S := darts diamond D
  have terms : 2*a*(∑ x ∈ S, sign z x * A x) ≤
      S.card*a^2 + ∑ x ∈ S, (A x)^2 := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold sign
    split
    · linarith only [sq_nonneg (a-A x)]
    · linarith only [sq_nonneg (a+A x)]
  have sa := (abs_le.mp (signed_avg diamond D g n hn)).1
  rw [signed_sum] at sa
  have f := flux_sum diamond D r (g.balanced diamond D) n
  have nb := (abs_le.mp (extra m (fun x => flow z.x (x,3)-flow z.y (x,3))
    (by intro x; unfold flow; cases z.x (x,3) <;> cases z.y (x,3) <;> norm_num))).1
  have fb := (abs_le.mp (extra m (traceFlux D r n)
    (fun x => flux_bound diamond D r n (x,3)))).2
  have count : (S.card : ℝ) ≤ 16*D.card := by exact_mod_cast darts_card diamond D
  have corr := mul_le_mul_of_nonneg_left (darts_box diamond m)
    (show 0 ≤ a*(n:ℝ) by positivity)
  unfold net traceFlux
  unfold traceFlux at fb
  dsimp only [S,A,r,D] at *
  linarith only [terms,f,fb,mul_le_mul_of_nonneg_left sa ha,
    mul_le_mul_of_nonneg_left nb ha,mul_le_mul_of_nonneg_right count (sq_nonneg a),corr]

end
end DiamondDimerizationEntropy.PairGraph
