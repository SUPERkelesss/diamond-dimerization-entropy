module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyNorm.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyMinor
public import DiamondDimerizationEntropy.HoneySpectrum
public import DiamondDimerizationEntropy.HoneyPad
public import DiamondDimerizationEntropy.BinetSub
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
noncomputable section
variable {n : ℕ}
 [NeZero n]
open Matrix Minors

def bordered (a b : ℝ) (p : Bool × Bool) : Matrix (Mask n) (Mask n) ℝ :=
  Matrix.of fun S T => ringSum a b (left S p.1) (right T p.2)

omit [NeZero n] in
theorem border_bound (a b : ℝ) (p : Bool × Bool) (x : Mask n → ℝ) :
    ∑ i, (bordered a b p *ᵥ x) i ^ 2 ≤ (spectrum (n+2) a b)^2 * ∑ i, (x i)^2 := by
  apply sub_bound _ _ _ _ (left_inj n p.1) (right_inj n p.2) _ (spectrum_bound _ a b)
  intro S T
  apply minor_open (by omega)
  intro i hi
  have : i ≠ Fin.last (n+1) := by
    rintro rfl
    exact mem_left_last S _ hi
  have : i.val ≠ n+1 := fun h => this (Fin.ext h)
  omega

theorem row_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : Mask n → ℝ) :
    ∑ i, (row a b *ᵥ x) i ^ 2 ≤ (4*(1+1/b)*spectrum (n+2) a b)^2 * ∑ i, (x i)^2 := by
  let y := fun i => |x i|
  let M := fun p : Bool × Bool => bordered (n:=n) a b p
  let c := 1+1/b
  have small (i) : |(row a b *ᵥ x) i| ≤ c * ∑ p, (M p *ᵥ y) i := by
    simp only [mulVec,dotProduct]
    rw [sum_comm (s := (univ : Finset (Bool × Bool))),mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (row_nn ha hb.le _ _),← sum_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [Fintype.sum_prod_type,bordered,of_apply,M,c] using row_le ha hb i j
  have point (i) : (row a b *ᵥ x) i ^ 2 ≤ c^2 * (4 * ∑ p, ((M p *ᵥ y) i)^2) := by
    have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Bool × Bool))
      (fun _ => (1:ℝ)) (fun p => (M p *ᵥ y) i)
    rw [← sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (small i) 2)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    norm_num at cs
    exact cs
  refine (sum_le_sum (fun i _ => point i)).trans ?_
  rw [← mul_sum,← mul_sum,sum_comm]
  apply le_trans (b := c^2 * (4 * ∑ _p : Bool × Bool,
    spectrum (n+2) a b ^ 2 * ∑ i, (y i)^2))
  · gcongr with p
    exact border_bound _ _ p y
  simp only [y,sq_abs,c,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end

end DiamondDimerizationEntropy.Honey
