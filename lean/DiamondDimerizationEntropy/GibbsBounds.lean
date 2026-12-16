module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsBounds.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsBlock
import DiamondDimerizationEntropy.PairTilt
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

private theorem log_bound {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ) {c : ℝ}
    (h : ∀ x, |f x - g x| ≤ c) :
    |Real.log (∑ x, Real.exp (f x)) - Real.log (∑ x, Real.exp (g x))| ≤ c := by
  have one (a b : α → ℝ) (le : ∀ x, a x - b x ≤ c) :
      Real.log (∑ x, Real.exp (a x)) ≤ c + Real.log (∑ x, Real.exp (b x)) := by
    have pos (u : α → ℝ) : 0 < ∑ x, Real.exp (u x) :=
      sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    rw [← Real.exp_le_exp,Real.exp_log (pos a),Real.exp_add,Real.exp_log (pos b),mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (le x)
  have fg := one f g fun x => (abs_le.mp (h x)).2
  have gf := one g f fun x => by rw [← neg_sub]; exact neg_le.mp (abs_le.mp (h x)).1
  rw [abs_le]
  constructor <;> linarith

theorem free_diff (D : Finset Cell) {f h : Tilt} {ε : ℝ} (near : ∀ i, |f i-h i| ≤ ε) :
    |freeLog D f - freeLog D h| ≤ 4*ε*D.card :=
  log_bound (fun X : Table diamond D => energy D f X.val) (fun X => energy D h X.val)
    fun X => energy_shift D near X.val

theorem local_diff (d : ℕ) (v : Bits → ℝ) {f h : Tilt} {ε : ℝ} (near : ∀ i, |f i-h i| ≤ ε) :
    |localLog d f v - localLog d h v| ≤ 4*ε*(cube 0 d).card := by
  unfold localLog
  refine log_bound _ _ fun X => ?_
  rw [add_sub_add_right_eq_sub]
  exact energy_shift _ near _

theorem free_lower (D : Finset Cell) (h : Tilt) : -4*D.card*cost h ≤ freeLog D h := by
  have near (i : Fin 4) : |h i - (0 : Tilt) i| ≤ cost h := by
    rw [Pi.zero_apply,sub_zero]
    exact single_le_sum (f := fun i => |h i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have pos : 0 ≤ freeLog D 0 := by
    apply Real.log_nonneg
    obtain ⟨X⟩ := (inferInstance : Nonempty (Table diamond D))
    have le := single_le_sum (f := fun Y : Table diamond D => Real.exp (energy D 0 Y.val))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ X)
    exact le_trans (by simp [energy]) le
  linarith only [pos,(abs_le.mp (free_diff D near)).1]

end DiamondDimerizationEntropy.PairGraph
