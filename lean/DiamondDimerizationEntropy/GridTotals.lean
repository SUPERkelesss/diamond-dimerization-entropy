module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridTotals.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridTotal
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset Filter

theorem cube_upper {D S : Finset Cell} {R : ℕ} (inside : ∀ o ∈ S, cube o R ⊆ D)
    (q : Cell → ℝ) (b : ∀ x ∈ D, 0 ≤ q x) :
    (∑ o ∈ S, ∑ x ∈ cube o R, q x) ≤ (2*(R:ℝ)+1)^3 * ∑ x ∈ D, q x := by
  have eq (o : Cell) (ho : o ∈ S) :
      (∑ x ∈ cube o R, q x) = ∑ x ∈ D, if o ∈ cube x R then q x else 0 := by
    rw [← sum_filter]
    have e : D.filter (fun x => o ∈ cube x R) = cube o R := by
      ext x
      rw [mem_filter,mem_cube_comm (x := x) (y := o)]
      exact and_iff_right_of_imp (fun h => inside o ho h)
    rw [e]
  rw [sum_congr rfl eq,sum_comm,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (b x hx)
  have bound : (S.filter (fun o => o ∈ cube x R)).card ≤ (2*R+1)^3 :=
    (card_le_card (fun _ ho => (mem_filter.mp ho).2)).trans_eq (card_cube x R)
  exact_mod_cast bound

theorem cube_inside (n M : ℕ) (h : M ≤ n) :
    ∀ o ∈ cube 0 (n-M), cube o M ⊆ cube 0 n := by
  intro o ho x hx
  simpa only [Nat.sub_add_cancel h] using cube_ball ho hx

theorem small_collar (M : ℕ) :
    Tendsto (fun n : ℕ => ((cube 0 (n-M)).card : ℝ)/(cube 0 n).card) atTop (nhds 1) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := 2*(M:ℝ))).div_atTop ht)
  rw [sub_zero] at h
  have p := h.pow 3
  rw [one_pow] at p
  refine p.congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  simp only [card_cube,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub hn,← div_pow]
  congr 1
  field_simp
  ring

end DiamondDimerizationEntropy.Grid3
