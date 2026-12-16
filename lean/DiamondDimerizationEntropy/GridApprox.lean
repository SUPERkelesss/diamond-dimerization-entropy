module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridApprox.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridRational
public import DiamondDimerizationEntropy.GridRepeat
public import DiamondDimerizationEntropy.GridRepeatBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3

theorem approximate (a : Fin 4 → ℝ) (b : ∀ i, 0 < a i ∧ a i < 1)
    (h : ∑ i, a i = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Wire → ℝ) (L : ℕ), (∀ D, Law (fun _ => true) D 1 F) ∧
      (∀ e, F e = 0 ∨ F e = 1) ∧ ∀ d : ℕ, L ≤ d → ∀ (x : Cell) (i : Fin 4),
        |(∑ y ∈ cube 0 d, (F (x+y,i)-a i))/((2*(d:ℝ)+1)^3)| ≤ ε := by
  have he' := half_pos he
  obtain ⟨p,s,hp,cop,hs,close⟩ := approx_prime a b h he'
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr hp
  let v := fun i => (s i:ℝ)/p
  have total : ∑ i, v i = 1 := by
    unfold v
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum, hs, mul_inv_cancel₀ pos.ne']
  have range_v (i : Fin 4) : 0 ≤ v i ∧ v i ≤ 1 :=
    ⟨by unfold v; positivity, (div_le_one pos).mpr (Nat.cast_le.mpr (close i).1)⟩
  have binary := stripe_binary v range_v
  obtain ⟨L,hL⟩ := exists_nat_gt ((p:ℝ)/(ε/2))
  refine ⟨stripe v,L,stripe_law v total,binary,?_⟩
  intro d hd x i
  have small : (p:ℝ)/(2*(d:ℝ)+1) ≤ ε/2 := by
    have lt := (div_lt_iff₀ he').mp (hL.trans_le (Nat.cast_le.mpr hd))
    rw [div_le_iff₀ (by positivity)]
    linarith only [lt,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) he.le]
  let q := fun z : Cell => stripe v (z,i) - v i
  have bound (z : Cell) : |q z| ≤ 1 := by
    obtain ⟨lo,hi⟩ := range_v i
    unfold q
    rcases binary (z,i) with e|e <;> rw [e,abs_le] <;> constructor <;> linarith
  have period (z : Cell) : (∑ j ∈ range p, q (z+j • e2)) = 0 := by
    unfold q v
    rw [sum_sub_distrib,stripe_period hp s cop,sum_const,card_range,nsmul_eq_mul,
      mul_div_cancel₀ _ pos.ne',sub_self]
  have main := (repeat_bound q hp bound period x d).trans small
  have eq : (∑ y ∈ cube 0 d, (stripe v (x+y,i)-a i))/((2*(d:ℝ)+1)^3) =
      (∑ y ∈ cube 0 d, q (x+y))/((2*(d:ℝ)+1)^3) + (v i-a i) := by
    have split (y : Cell) : stripe v (x+y,i)-a i = q (x+y) + (v i-a i) := by
      unfold q
      ring
    simp only [split,sum_add_distrib,sum_const,nsmul_eq_mul,card_cube]
    push_cast
    rw [add_div,mul_div_cancel_left₀ _ (by positivity)]
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add main (close i).2.le).trans_eq (add_halves ε))

end DiamondDimerizationEntropy.GridIce
