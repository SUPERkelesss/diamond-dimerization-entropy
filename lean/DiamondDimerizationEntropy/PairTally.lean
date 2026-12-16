module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairTally.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridExceptional
public import DiamondDimerizationEntropy.PairAverage
public import DiamondDimerizationEntropy.PairObstacle
public import DiamondDimerizationEntropy.PairScale

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section
variable {a : Tilt} {δ : ℝ} {k j R m L n : ℕ}

variable {t u : ℝ}

theorem slack_enough (R H L n : ℕ) (u : ℝ) : enough R H L n (slack R H L n u) u := by
  unfold enough slack toll
  have p : 2*(R:ℝ)+1 ≠ 0 := by positivity
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp
  ring_nf
  exact le_rfl

open scoped Classical in
theorem expected_incident (D S : Finset Cell) (f g : Tilt) (R n : ℕ)
    (sub : ∀ o ∈ S, cube o (2*R) ⊆ D) (_hu : 0 < u) :
    u*(∑ i ∈ S, LocalEdit.freq (pairLaw diamond D f g) (incident D R n u i)) ≤
      mean D f g (fun z => ∑ x ∈ D, PairGraph.defect D (routes D z) n x) := by
  rw [← mean_mark,← mean_mul]
  apply mean_mono
  intro z
  let B := PairGraph.defect D (routes D z) n
  have non (x : Cell) : 0 ≤ B x := abs_nonneg _
  have pin : ∀ o ∈ S, plane o R ⊆ D := fun o ho x hx =>
    sub o ho (cube_mono o (by omega) (mem_plane.mp hx).1)
  apply le_of_mul_le_mul_left _ (show 0 < (2*(R:ℝ)+1)^2 by positivity)
  apply le_trans _ (plane_upper pin B (fun x _ => non x))
  rw [← mul_assoc,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · next h => rw [mul_one]; exact le_of_lt h
  rw [mul_zero]
  exact sum_nonneg fun _ _ => non _

def penalty (h : Tilt) (R : ℕ) (u : ℝ) :=
  1 + Real.log 2 / (award h (2*R+2) * u)

def expense (h : Tilt) (R m n : ℕ) :=
  (2*(horizon R m n:ℝ)+1)^3 * 16 / award h (2*R+2)

theorem penalty_pos (h : Tilt) (R : ℕ) (hu : 0 < u) : 0 < penalty h R u := by
  have v := award_pos h (2*R+2)
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold penalty
  positivity

theorem expense_pos (h : Tilt) (R m n : ℕ) : 0 < expense h R m n := by
  have v := award_pos h (2*R+2)
  unfold expense
  positivity

open scoped Classical in
theorem tally (D S : Finset Cell) (p : Ready a δ k m j) (hr : depth j ≤ R)
    (w : 2*R+1 ≤ k*j) (hn : 0 < n) (le : 2*L ≤ R) (hu : 0 < u)
    (sub : ∀ o ∈ S, cube o (2*R) ⊆ D) {f g h : Tilt} {ε : ℝ}
    (nf : ∀ i, |f i-h i| ≤ ε) (ng : ∀ i, |g i-h i| ≤ ε) :
    mean D f g (fun z => ∑ x ∈ D, PairGraph.defect D (routes D z) n x) +
      (∑ i ∈ S, LocalEdit.freq (pairLaw diamond D f g)
        (trigger D m a R L n (rate k δ*j^3) (slack R (depth j) L n u) i)) ≤
      penalty h R u * mean D f g (fun z => ∑ x ∈ D, PairGraph.defect D (routes D z) n x) +
        expense h R m n * ε * D.card := by
  have t := transfer D p hr w hn le (slack_enough R (depth j) L n u) sub nf ng
  have b := expected_incident D S f g R n sub hu
  have v := award_pos h (2*R+2)
  have c := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold penalty expense
  field_simp
  linarith only [mul_le_mul_of_nonneg_left t hu.le,mul_le_mul_of_nonneg_left b c.le]
end

end DiamondDimerizationEntropy.PairGraph
