module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridMove.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBoundary
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem move_bound (S : Finset Cell) (d : Cell) (q : Cell → ℝ) {c : ℝ}
    (b : ∀ x, |q x| ≤ c) :
    |(∑ x ∈ S, q (x+d)) - ∑ x ∈ S, q x| ≤ 2*(side S d).card*c := by
  have eq : (∑ x ∈ S with x+d ∈ S, q (x+d)) = ∑ x ∈ S with x + -d ∈ S, q x := by
    apply sum_bij' (fun x _ => x+d) (fun x _ => x + -d)
    · intro x hx
      obtain ⟨a,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,by simpa using a⟩
    · intro x hx
      obtain ⟨a,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,by simpa using a⟩
    · intro x _; simp
    · intro x _; simp
    · intro x _; rfl
  have bd (D : Finset Cell) (f : Cell → Cell) :
      |∑ x ∈ D, q (f x)| ≤ D.card*c := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => b (f x)).trans_eq ?_)
    simp
  rw [← sum_filter_add_sum_filter_not S (fun x => x+d ∈ S) (fun x => q (x+d)),
    ← sum_filter_add_sum_filter_not S (fun x => x + -d ∈ S) q,eq,add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ((add_le_add (bd (side S d) (·+d)) (bd (side S (-d)) id)).trans_eq ?_)
  rw [side_neg]
  ring

theorem move_steps (S : Finset Cell) (d : Cell) (q : Cell → ℝ) {c : ℝ}
    (b : ∀ x, |q x| ≤ c) (h : ℤ) :
    |(∑ x ∈ S, q (x+h • d)) - ∑ x ∈ S, q x| ≤ 2*|(h:ℝ)| * (side S d).card*c := by
  have aux (v : Cell) (n : ℕ) :
      |(∑ x ∈ S, q (x+n • v)) - ∑ x ∈ S, q x| ≤ 2*(n:ℝ)*(side S v).card*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := move_bound S v (fun x => q (x+n • v)) (fun x => b _)
      simp only [succ_nsmul,add_comm (n • v) v,← add_assoc]
      refine (abs_sub_le _ (∑ x ∈ S, q (x+n • v)) _).trans
        ((add_le_add step ih).trans_eq ?_)
      rw [Nat.cast_succ]
      ring
  rcases le_total 0 h with hp | hp
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hp
    simpa using aux d n
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hp)
    rw [show h = -(n:ℤ) by omega]
    simpa [side_neg] using aux (-d) n

end DiamondDimerizationEntropy.Grid3
