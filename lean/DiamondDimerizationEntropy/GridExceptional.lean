module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridExceptional.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridTotals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset
noncomputable section

def area (R : ℕ) : ℝ := (2*(R:ℝ)+1)^2

def countOn (S : Finset Cell) (E : Cell → Prop) [DecidablePred E] :=
  ∑ i ∈ S, if E i then (1:ℝ) else 0

theorem exceptional {D S : Finset Cell} {R : ℕ}
    (inside : ∀ o ∈ S, cube o (2*R) ⊆ D)
    (F L B Q : Cell → ℝ) (E : Cell → Prop) [DecidablePred E]
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c)
    (b : ∀ x ∈ D, F x ≤ 1 ∧ 0 ≤ L x ∧ 0 ≤ B x ∧ 0 ≤ Q x)
    (test : ∀ o ∈ S, (∑ x ∈ cube o (2*R), Q x) ≤ c → ¬E o →
      planeTotal F R o ≤ area R*t + 2*planeTotal L R o + planeTotal B R o) :
    (∑ x ∈ D, F x) ≤ ((D.card:ℝ)-S.card) + t*D.card + 2*(∑ x ∈ D, L x) +
      (∑ x ∈ D, B x) + ((4*(R:ℝ)+1)^3/c)*(∑ x ∈ D, Q x) + countOn S E := by
  have hp : 0 < area R := by unfold area; positivity
  have sub (o : Cell) (ho : o ∈ S) : plane o R ⊆ D := by
    intro x hx
    apply inside o ho
    simp only [plane,box,mem_product,mem_Icc] at hx
    rw [mem_cube]
    simp only [abs_le]
    omega
  have sc : (S.card:ℝ) ≤ D.card := by
    apply Nat.cast_le.mpr
    exact card_le_card fun o ho => inside o ho (by simp [mem_cube])
  let mass := fun o => ∑ x ∈ cube o (2*R), Q x
  have localBound (o : Cell) (ho : o ∈ S) :
      planeTotal F R o ≤ area R*t + 2*planeTotal L R o + planeTotal B R o +
        (area R/c)*mass o + area R*(if E o then 1 else 0) := by
    have cap : planeTotal F R o ≤ area R := by
      refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x hx => (b x (sub o ho hx)).1).trans_eq ?_
      simp [area,card_plane]
    have q0 : 0 ≤ mass o := sum_nonneg fun x hx => (b x (inside o ho hx)).2.2.2
    have l0 : 0 ≤ planeTotal L R o := sum_nonneg fun x hx => (b x (sub o ho hx)).2.1
    have b0 : 0 ≤ planeTotal B R o := sum_nonneg fun x hx => (b x (sub o ho hx)).2.2.1
    have p0 : 0 ≤ area R*t + 2*planeTotal L R o + planeTotal B R o := by positivity
    have m0 := mul_nonneg (div_pos hp hc).le q0
    by_cases he : E o
    · rw [ite_eq_left he,mul_one]
      exact cap.trans (le_add_of_nonneg_left (add_nonneg p0 m0))
    rw [ite_eq_right he,mul_zero,add_zero]
    rcases le_or_gt (mass o) c with good | bad
    · exact (test o ho good he).trans (le_add_of_nonneg_right m0)
    have ge := mul_le_mul_of_nonneg_left bad.le (div_pos hp hc).le
    rw [div_mul_cancel₀ _ hc.ne'] at ge
    exact cap.trans (ge.trans (le_add_of_nonneg_left p0))
  have total := sum_le_sum localBound
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at total
  have lo := plane_lower sub F (fun x hx => (b x hx).1)
  have l := plane_upper sub L (fun x hx => (b x hx).2.1)
  have v := plane_upper sub B (fun x hx => (b x hx).2.2.1)
  have q : (∑ o ∈ S, mass o) ≤ (4*(R:ℝ)+1)^3 * ∑ x ∈ D, Q x := by
    have e := cube_upper inside Q (fun x hx => (b x hx).2.2.2)
    rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at e
    exact e
  have qa := mul_le_mul_of_nonneg_left q (div_pos hp hc).le
  have sa := mul_le_mul_of_nonneg_left sc (mul_nonneg hp.le ht)
  apply le_of_mul_le_mul_left _ hp
  unfold countOn
  unfold area at total qa sa ⊢
  simp only [div_eq_mul_inv] at total qa ⊢
  linarith only [lo,total,l,v,qa,sa]

end
end DiamondDimerizationEntropy.Grid3
