module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairStats.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairSeen
public import DiamondDimerizationEntropy.PairVariance
public import DiamondDimerizationEntropy.PairCarve
public import DiamondDimerizationEntropy.PairAverage
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section

variable (D : Finset Cell) (f g : Tilt)

def seenRate (n : ℕ) :=
  mean D f g (fun z => ∑ x ∈ D, seen D (routes D z) n x) / D.card

def powerRate (n : ℕ) :=
  mean D f g (fun z => strength D (routes D z) n) / D.card

private theorem rate_range (V : Chain D → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z, 0 ≤ V z ∧ V z ≤ b*D.card) :
    0 ≤ mean D f g V / D.card ∧ mean D f g V / D.card ≤ b := by
  have lo := mean_mono D f g (V := fun _ => 0) (W := V) (fun z => (h z).1)
  have hi := mean_mono D f g (V := V) (W := fun _ => b*D.card) (fun z => (h z).2)
  rw [mean_const] at lo hi
  refine ⟨div_nonneg lo (Nat.cast_nonneg _),?_⟩
  rcases D.card.eq_zero_or_pos with e | e
  · simpa only [e,Nat.cast_zero,div_zero] using hb
  · exact (div_le_iff₀ (Nat.cast_pos.mpr e : (0:ℝ) < D.card)).mpr hi

theorem seenRate_range (n : ℕ) : 0 ≤ seenRate D f g n ∧ seenRate D f g n ≤ 1 := by
  unfold seenRate
  apply rate_range D f g _ zero_le_one
  intro z
  refine ⟨sum_nonneg fun x _ => (seen_range D (routes D z) n x).1,?_⟩
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x _ =>
    (seen_range D (routes D z) n x).2).trans_eq ?_
  simp

theorem seenRate_mono : Monotone (seenRate D f g) := by
  intro n m h
  exact div_le_div_of_nonneg_right (mean_mono D f g (fun z =>
    sum_le_sum fun x _ => seen_mono D (routes D z) h x)) (Nat.cast_nonneg _)

theorem powerRate_range (n : ℕ) : 0 ≤ powerRate D f g n ∧ powerRate D f g n ≤ 16 :=
  rate_range D f g _ (by norm_num) (fun z => strength_range D (routes D z) n)

theorem powerRate_mono (n : ℕ) : powerRate D f g (2*n) ≤ powerRate D f g n := by
  unfold powerRate
  refine div_le_div_of_nonneg_right (mean_mono D f g ?_) (Nat.cast_nonneg _)
  intro z
  have h := (sum_nonneg fun x _ => sq_nonneg (PairGraph.defect D (routes D z) n x)).trans
    (defect_energy D (routes D z) n)
  linarith only [h]

end
end DiamondDimerizationEntropy.PairGraph
