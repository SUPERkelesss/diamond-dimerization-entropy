module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyFourier.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset ComplexConjugate
noncomputable section

variable (n : ℕ) [NeZero n]

def wave (j : Fin n) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j.val:ℂ)/n)

def fourier : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (↑(Real.sqrt n) : ℂ)⁻¹ * wave n j ^ i.val

omit [NeZero n] in
private theorem wave_eq (j : Fin n) :
    wave n j = Complex.exp (2*(Real.pi:ℂ)*Complex.I/n)^j.val := by
  rw [wave,← Complex.exp_nat_mul]
  congr 1
  ring

theorem wave_pow (j : Fin n) : wave n j ^ n = 1 := by
  rw [wave_eq,pow_right_comm,(Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one,one_pow]

theorem wave_injective : Function.Injective (wave n) := by
  intro i j h
  rw [wave_eq,wave_eq] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_inj i.isLt j.isLt h)

theorem advance (i j : Fin n) : fourier n (i+1) j = fourier n i j * wave n j := by
  have modpow (k : ℕ) : wave n j ^ (k%n) = wave n j ^ k := by
    calc
      _ = wave n j ^ (k%n+n*(k/n)) := by rw [pow_add,pow_mul,wave_pow,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  simp only [fourier,Matrix.of_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod,modpow,pow_succ,
    mul_assoc]

private theorem ortho (i j : Fin n) :
    (∑ k : Fin n, (conj (wave n i) * wave n j)^k.val) = if i = j then (n:ℂ) else 0 := by
  have one : conj (wave n i) * wave n i = 1 := by
    rw [Complex.conj_mul',Complex.norm_eq_one_of_pow_eq_one (wave_pow n i) (NeZero.ne n)]
    simp
  by_cases e : i = j
  · subst j
    simp [one]
  have ne : conj (wave n i) * wave n j ≠ 1 := by
    intro he
    have nz : conj (wave n i) ≠ 0 := left_ne_zero_of_mul_eq_one one
    exact e (wave_injective n (mul_left_cancel₀ nz (one.trans he.symm)))
  rw [ite_eq_right e,Fin.sum_univ_eq_sum_range (fun k => (conj (wave n i)*wave n j)^k) n]
  rw [geom_sum_eq ne,mul_pow,← map_pow,wave_pow,wave_pow,map_one,one_mul,sub_self,zero_div]

theorem unitary : (fourier n).conjTranspose * fourier n = 1 := by
  have sq : (↑(Real.sqrt n) : ℂ) * ↑(Real.sqrt n) = n := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.one_apply]
  have term (k : Fin n) :
      (fourier n).conjTranspose i k * fourier n k j =
        (n:ℂ)⁻¹ * (conj (wave n i) * wave n j)^k.val := by
    simp only [Matrix.conjTranspose_apply,fourier,Matrix.of_apply,Complex.star_def,map_mul,
      map_inv₀,Complex.conj_ofReal,map_pow,mul_pow]
    rw [mul_mul_mul_comm,← mul_inv, sq]
  simp only [term,← mul_sum,ortho]
  split <;> simp [NeZero.ne n]

end
end DiamondDimerizationEntropy.Honey
