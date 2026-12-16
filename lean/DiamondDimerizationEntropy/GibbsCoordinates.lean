module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsCoordinates.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRestrict
public import DiamondDimerizationEntropy.PairThreshold
import Mathlib.Tactic.Positivity

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def empirical (m : ℕ) (X : Bits) (i : Fin 4) : ℝ :=
  totalAt (cube 0 m) i X / (cube 0 m).card

private theorem vol (m : ℕ) : 0 < ((cube 0 m).card : ℝ) := by
  rw [card_cube]
  positivity

theorem empirical_range (m : ℕ) (X : Bits) (i : Fin 4) :
    0 ≤ empirical m X i ∧ empirical m X i ≤ 1 := by
  unfold empirical totalAt
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (vol m).le
  · rw [div_le_iff₀ (vol m), one_mul]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_).trans_eq ?_
    · unfold flow
      cases X (x,i) <;> simp
    · simp

theorem empirical_sum (m : ℕ) (X : Table diamond (cube 0 m)) :
    ∑ i, empirical m X.val i = 1 := by
  simp only [empirical, totalAt, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have e : (∑ x ∈ cube 0 m, ∑ i, flow X.val (x,i)) = ∑ _x ∈ cube 0 m, (1:ℝ) :=
    sum_congr rfl fun x hx => ((legal_iff diamond _ X.val).mp X.property.1 x hx).1
  rw [e, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_eq_iff (vol m).ne', mul_comm]

theorem piece_abs (m : ℕ) (o : Cell) (X : Bits) (a : Tilt) :
    noise m (centered a X) o = ∑ i, |empirical m (piece m o X) i - a i| := by
  unfold noise
  refine sum_congr rfl fun i _ => ?_
  have e : totalAt (cube 0 m) i (piece m o X) = ∑ y ∈ cube 0 m, flow X (o+y,i) :=
    sum_congr rfl fun y hy => by simp only [flow, piece_eq m o X hy]
  have vc : ((cube 0 m).card:ℝ) = (2*(m:ℝ)+1)^3 := by
    rw [card_cube]
    push_cast
    rfl
  simp only [centered, sum_sub_distrib, sum_const, nsmul_eq_mul, ← vc, empirical, e,
    sub_div, mul_div_cancel_left₀ _ (vol m).ne']

theorem empirical_energy (m : ℕ) (X : Bits) (h : Tilt) :
    energy (cube 0 m) h X = (cube 0 m).card * ∑ i, h i * empirical m X i := by
  unfold energy
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, empirical, totalAt, ← mul_div_assoc, mul_div_cancel₀ _ (vol m).ne']

end
end DiamondDimerizationEntropy.PairGraph
