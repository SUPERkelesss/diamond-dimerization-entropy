module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridRepeat.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridRotation
public import DiamondDimerizationEntropy.GridStripe
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3

variable {p : ℕ} (hp : 0 < p) (s : Fin 4 → ℕ) (cop : Nat.Coprime (s 1) p)
include hp cop

theorem stripe_period (x : Cell) (i : Fin 4) :
    (∑ j ∈ range p, stripe (fun k => (s k:ℝ)/p) (x+j • e2,i)) = (s i:ℝ) := by
  let a := fun k => (s k:ℝ)/p
  let t := phase a x + «prefix» a i
  have shift (j : ℕ) : phase a (x+j • e2) + «prefix» a i = t+(j:ℝ)*s 1/p := by
    simp [phase,e2,t,a]
    ring
  have h := congrArg (fun z : ℤ => (z:ℝ)) (rotation_sum hp (s 1) cop t (s i))
  simp only [Int.cast_sum,Int.cast_sub,Int.cast_natCast] at h
  change (∑ j ∈ range p, stripe a (x+j • e2,i)) = _
  simp only [stripe,shift]
  exact h

theorem stripe_periods (x : Cell) (i : Fin 4) (n : ℕ) :
    (∑ j ∈ range (n*p), stripe (fun k => (s k:ℝ)/p) (x+j • e2,i)) = (n:ℝ)*s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp only [add_smul,← add_assoc]
    rw [stripe_period hp s cop]

theorem stripe_Icc (x : Cell) (i : Fin 4) (l : ℤ) (n : ℕ) :
    (∑ j ∈ Icc l (l+↑(n*p)-1), stripe (fun k => (s k:ℝ)/p) (x+j • e2,i)) =
      (n:ℝ)*s i := by
  rw [← stripe_periods hp s cop (x+l • e2) i n]
  symm
  apply sum_bij (fun (j : ℕ) _ => l+(j:ℤ))
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro j _ k _ eq
    omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨(j-l).toNat,mem_range.mpr (by omega),by omega⟩
  · intro j _
    rw [add_smul, natCast_zsmul, add_assoc]

end DiamondDimerizationEntropy.GridIce
