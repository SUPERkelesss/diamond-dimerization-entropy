module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsProbe.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsCoordinates
public import DiamondDimerizationEntropy.GibbsAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Real
noncomputable section

def probe (d : ℕ) (a l : Tilt) (t : ℝ) (i : Fin 4) (X : Bits) :=
  vol d*t*(|empirical d X i - a i| + ∑ j, l j * (empirical d X j-a j))

def ray (h v : Tilt) (t : ℝ) : Tilt := fun i => h i+t*v i

def plus (l : Tilt) (i : Fin 4) : Tilt := fun j => l j + if j=i then 1 else 0

def minus (l : Tilt) (i : Fin 4) : Tilt := fun j => l j - if j=i then 1 else 0

theorem probe_bound (d : ℕ) (a h l : Tilt) (t : ℝ) (i : Fin 4) {B : ℝ}
    (up : pressure d (ray h (plus l i) t) - t * (∑ j, plus l i j * a j) ≤ B)
    (down : pressure d (ray h (minus l i) t) - t * (∑ j, minus l i j * a j) ≤ B) :
    blockCost d h (probe d a l t i) ≤ B + Real.log 2 / vol d := by
  let W := fun (v : Tilt) (X : Table diamond (cube 0 d)) =>
    energy (cube 0 d) (ray h v t) X.val - vol d*t*(∑ j, v j * a j)
  have upper (v : Tilt) (hv : pressure d (ray h v t) - t * (∑ j, v j * a j) ≤ B) :
      (∑ X, exp (W v X)) ≤ exp (B * vol d) := by
    simp only [W, exp_sub, div_eq_mul_inv, ← sum_mul]
    change part diamond (cube 0 d) (ray h v t) * _ ≤ _
    rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add,
      ← log_le_iff_le_exp (part_pos _ _ _)]
    rw [pressure, freeLog, sub_le_iff_le_add, div_le_iff₀ (vol_pos d)] at hv
    linarith only [hv]
  have shift (v : Tilt) (X : Table diamond (cube 0 d)) :
      W v X = energy (cube 0 d) h X.val +
        vol d*t*(∑ j, v j * (empirical d X.val j-a j)) := by
    unfold W
    rw [empirical_energy, empirical_energy]
    simp only [ray, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, mul_sub, sum_sub_distrib, vol]
    ring
  rw [blockCost, localLog, div_le_iff₀ (vol_pos d), add_mul, div_mul_cancel₀ _ (vol_pos d).ne',
    log_le_iff_le_exp (sum_pos (fun _ _ => exp_pos _) univ_nonempty), exp_add,
    exp_log (by norm_num : (0:ℝ) < 2), mul_two]
  refine le_trans ?_ (add_le_add (upper _ up) (upper _ down))
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rcases le_total 0 (empirical d X.val i - a i) with hp | hp
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [shift, probe, abs_of_nonneg hp]
    simp only [plus, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    exact le_of_eq (by rw [add_comm (empirical d X.val i - a i)])
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [shift, probe, abs_of_nonpos hp]
    simp only [minus, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    exact le_of_eq (by rw [sub_eq_neg_add (∑ j, l j * (empirical d X.val j - a j))])

end
end DiamondDimerizationEntropy.PairGraph
