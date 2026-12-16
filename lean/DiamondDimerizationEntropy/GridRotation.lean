module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridRotation.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset

private theorem rotation_step {p : ℕ} (hp : 0 < p) (s : ℕ) (cop : Nat.Coprime s p) (t : ℝ) :
    (∑ j ∈ range p, (⌊t+(j:ℝ)*s/p + 1/(p:ℝ)⌋ - ⌊t+(j:ℝ)*s/p⌋)) = (1:ℤ) := by
  let f := fun j : ℕ => (j*s)%p
  let F := fun j : ℕ => ⌊t+(j:ℝ)/p⌋
  have hn : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have inj : Set.InjOn f (range p) := by
    intro i hi j hj eq
    have me : i ≡ j [MOD p] := Nat.ModEq.cancel_right_of_coprime cop.symm eq
    change i%p = j%p at me
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at me
  have perm : (range p).image f = range p := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injOn inj).ge
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hp)
  calc
    _ = ∑ j ∈ range p, (F (f j+1) - F (f j)) := by
      refine sum_congr rfl fun j _ => ?_
      have split : (j:ℝ)*s/p = (f j:ℝ)/p + ((j*s/p : ℕ):ℝ) := by
        have e : (f j:ℝ) + (p:ℝ)*((j*s/p : ℕ):ℝ) = (j:ℝ)*s := by
          exact_mod_cast Nat.mod_add_div (j*s) p
        rw [← e,add_div,mul_div_cancel_left₀ _ hn]
      rw [split,← add_assoc,add_right_comm _ (((j*s/p : ℕ):ℝ)),Int.floor_add_natCast,
        Int.floor_add_natCast,add_sub_add_right_eq_sub]
      simp only [F,Nat.cast_add,Nat.cast_one,add_div,add_assoc]
    _ = ∑ j ∈ (range p).image f, (F (j+1)-F j) := by rw [sum_image inj]
    _ = 1 := by
      rw [perm,sum_range_sub]
      simp [F,hn,Int.floor_add_one]

theorem rotation_sum {p : ℕ} (hp : 0 < p) (s : ℕ) (cop : Nat.Coprime s p) (t : ℝ) (k : ℕ) :
    (∑ j ∈ range p, (⌊t+(j:ℝ)*s/p + k/(p:ℝ)⌋ - ⌊t+(j:ℝ)*s/p⌋)) = (k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ (R := ℤ),← ih,← rotation_step hp s cop (t+k/(p:ℝ)),← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_succ,add_div,← add_assoc,add_right_comm t ((j:ℝ)*s/p)]
    ring

end DiamondDimerizationEntropy.GridIce
