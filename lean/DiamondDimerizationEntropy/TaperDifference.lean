module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TaperDifference.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCutoff
public import DiamondDimerizationEntropy.GridWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3 Finset

theorem taper_difference {E : Type} [Fintype E] {n : ℕ} {l r : Cell}
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (hn : 0 < n) (s : Bool) (i : Fin 4) (x : E → Cell) (v : E → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (flat : ∀ u w, |∑ e, if x e ∈ box u w then v e else 0| ≤ B) :
    |∑ e, (n:ℝ)*(taper l r n (x e + off s i)-taper l r n (x e))*v e| ≤ 2 * B := by
  let d : ℤ := if s then 1 else -1
  have hd : |d| ≤ 1 := by cases s <;> norm_num [d]
  have X := weight_ramp l.1 r.1 hn
  have Y := weight_ramp l.2.1 r.2.1 hn
  have Z := weight_ramp l.2.2 r.2.2 hn
  have ht : (0:ℝ) ≤ 2 := by norm_num
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa [off] using mul_nonneg ht hB
  · have eq : off s 1 = (d,0,0) := by cases s <;> simp [off,e1,d]
    have q := weight_box (weight_diff h.1 hn d hd) Y Z ht zero_le_one zero_le_one x v B hB flat
    rw [one_mul,one_mul] at q
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun e _ => ?_))) q
    simp only [taper,eq,Prod.fst_add,Prod.snd_add,add_zero]
    ring
  · have eq : off s 2 = (0,d,0) := by cases s <;> simp [off,e2,d]
    have q := weight_box X (weight_diff h.2.1 hn d hd) Z zero_le_one ht zero_le_one x v B hB flat
    rw [one_mul,one_mul] at q
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun e _ => ?_))) q
    simp only [taper,eq,Prod.fst_add,Prod.snd_add,add_zero]
    ring
  · have q := weight_box X Y (weight_diff h.2.2 hn 1 (by norm_num))
      zero_le_one zero_le_one ht x v B hB flat
    rw [one_mul,one_mul] at q
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun e _ => ?_))) q
    simp only [taper,off,e3,Prod.fst_add,Prod.snd_add,add_zero]
    ring

end DiamondDimerizationEntropy.GridIce
