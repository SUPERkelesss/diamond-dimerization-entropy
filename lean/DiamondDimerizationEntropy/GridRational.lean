module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridRational.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section
namespace DiamondDimerizationEntropy.GridIce

private theorem sum_four {R : Type} [AddCommMonoid R] (a : Fin 4 → R) :
    ∑ i, a i = a 0 + a 1 + a 2 + a 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem approx_prime (a : Fin 4 → ℝ) (b : ∀ i, 0 < a i ∧ a i < 1)
    (h : ∑ i, a i = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ (p : ℕ) (s : Fin 4 → ℕ), 0 < p ∧ Nat.Coprime (s 1) p ∧ (∑ i, s i) = p ∧
      ∀ i, s i ≤ p ∧ |(s i:ℝ)/p - a i| < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (3/ε) (max (1/a 1) (3/(1-a 3))))
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes N
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr pr.pos
  obtain ⟨hε,hrest⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hp))
  obtain ⟨h₁,h₃⟩ := max_lt_iff.mp hrest
  have big := (div_lt_iff₀ he).mp hε
  have one := (div_lt_iff₀ (b 1).1).mp h₁
  have gap := (div_lt_iff₀ (sub_pos.mpr (b 3).2)).mp h₃
  let f := fun i => ⌊(p:ℝ)*a i⌋₊
  have lo (i) : (f i:ℝ) ≤ p*a i := Nat.floor_le (mul_pos pos (b i).1).le
  have up (i) : (p:ℝ)*a i < f i + 1 := Nat.lt_floor_add_one _
  have small (i) : f i < p := by
    have q := (lo i).trans_lt (mul_lt_of_lt_one_right pos (b i).2)
    exact_mod_cast q
  have nz : 0 < f 1 := by
    have : (0:ℝ) < f 1 := by linarith [up 1]
    exact_mod_cast this
  rw [sum_four] at h
  have total := congrArg (fun x : ℝ => (p:ℝ)*x) h
  have enough : f 0 + f 1 + f 2 ≤ p := by
    have : (f 0:ℝ) + f 1 + f 2 ≤ p := by
      linarith [lo 0,lo 1,lo 2,mul_pos pos (b 3).1]
    exact_mod_cast this
  let s := fun i : Fin 4 => if i = 3 then p - (f 0 + f 1 + f 2) else f i
  have sum : ∑ i, s i = p := by
    rw [sum_four]
    norm_num [s]
    omega
  have last : (s 3:ℝ) = p - ((f 0:ℝ) + f 1 + f 2) := by
    simp [s,Nat.cast_sub enough]
  refine ⟨p,s,pr.pos,?_,sum,?_⟩
  · have cp : Nat.Coprime (f 1) p := (pr.coprime_iff_not_dvd.mpr
      (fun hd => (small 1).not_ge (Nat.le_of_dvd nz hd))).symm
    simpa [s] using cp
  intro i
  by_cases hi : i = 3
  · subst i
    have lower : (p:ℝ)*a 3 ≤ s 3 := by linarith [lo 0,lo 1,lo 2]
    have upper : (s 3:ℝ) < p*a 3 + 3 := by linarith [up 0,up 1,up 2]
    constructor
    · have : (s 3:ℝ) ≤ p := by linarith
      exact_mod_cast this
    · rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ pos, div_lt_iff₀ pos]
      constructor <;> linarith
  · have eq : s i = f i := by simp [s,hi]
    rw [eq]
    refine ⟨(small i).le,?_⟩
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ pos, div_lt_iff₀ pos]
    constructor <;> linarith [lo i,up i]

end DiamondDimerizationEntropy.GridIce
