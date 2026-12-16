module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridMean.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridMove
public import DiamondDimerizationEntropy.GridCube
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem mean_bound {S T : Finset Cell} (q : Cell → ℝ) {c R : ℝ}
    (b : ∀ x, |q x| ≤ c) {m : ℕ} (sub : S ⊆ T)
    (h : ∀ d, d = e1 ∨ d = e2 ∨ d = e3 → ((side S d).card : ℝ) ≤ R) :
    |∑ x ∈ S, q x| ≤ (∑ x ∈ T, |(∑ y ∈ cube 0 m, q (x+y)) / ((2*(m:ℝ)+1)^3)|) +
      6*m*R*c := by
  have hc := (abs_nonneg _).trans (b 0)
  let F := fun y : Cell => ∑ x ∈ S, q (x+y)
  have step (z d : Cell) (hd : d = e1 ∨ d = e2 ∨ d = e3) (i : ℤ) (hi : |i| ≤ m) :
      |F (i • d+z)-F z| ≤ 2*m*R*c := by
    have bi : |(i:ℝ)| ≤ m := by exact_mod_cast hi
    simp only [F,← add_assoc]
    refine (move_steps S d (fun x => q (x+z)) (fun x => b _) i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left bi (by positivity)) (h d hd)
        (by positivity) (by positivity)) hc
  have bound (y : Cell) (hy : y ∈ cube 0 m) : |F 0-F y| ≤ 6*m*R*c := by
    simp only [mem_cube,Prod.fst_zero,Prod.snd_zero,sub_zero] at hy
    have eq : y = y.1 • e1 + (y.2.1 • e2 + (y.2.2 • e3 + 0)) := by
      ext <;> simp [e1,e2,e3]
    have a := step (y.2.1 • e2 + (y.2.2 • e3 + 0)) e1 (.inl rfl) _ hy.1
    have b' := step (y.2.2 • e3 + 0) e2 (.inr (.inl rfl)) _ hy.2.1
    have c' := step 0 e3 (.inr (.inr rfl)) _ hy.2.2
    rw [abs_sub_comm,eq]
    refine (abs_sub_le _ _ _).trans ((add_le_add a
      ((abs_sub_le _ _ _).trans (add_le_add b' c'))).trans_eq ?_)
    ring
  let N := (2*(m:ℝ)+1)^3
  have hn : 0 < N := by unfold N; positivity
  have card : ((cube 0 m).card : ℝ) = N := by rw [card_cube]; unfold N; push_cast; rfl
  have avg : |F 0 - (∑ y ∈ cube 0 m, F y)/N| ≤ 6*m*R*c := by
    have eq : F 0 - (∑ y ∈ cube 0 m, F y)/N = (∑ y ∈ cube 0 m, (F 0-F y))/N := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card,sub_div,mul_div_cancel_left₀ _ hn.ne']
    rw [eq,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card,mul_comm]
  have tri := abs_sub_le (F 0) ((∑ y ∈ cube 0 m, F y)/N) 0
  rw [sub_zero,sub_zero,add_comm] at tri
  have eq : F 0 = ∑ x ∈ S, q x := by simp [F]
  rw [← eq]
  refine tri.trans (add_le_add ?_ avg)
  unfold F
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [div_eq_mul_inv,N]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _

end DiamondDimerizationEntropy.Grid3
