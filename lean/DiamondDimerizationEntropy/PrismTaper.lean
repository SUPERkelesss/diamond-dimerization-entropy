module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismTaper.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismFold

/-! A lateral cutoff with an extra lattice spacing of clearance.
It is constant on every horizontal edge meeting the interior and on
every horizontal edge meeting the exterior. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter
noncomputable section

def Adj (p q : Raw) := |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

theorem adj_prev (p : Raw) (s : Bool) (j : Fin 3) : Adj p (p-hop s j) := by
  fin_cases j <;> cases s <;> simp [Adj,hop,sign]

structure Taper (W : ℕ) (S : Finset Raw) (η : ℝ) (χ : Raw → ℝ) : Prop where
  unit : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1
  near : ∀ p q, Adj p q → |χ p - χ q| ≤ η
  full : ∀ p ∈ S, ∀ q, Adj p q → χ q = 1
  zero : ∀ p ∉ square W, ∀ q, Adj p q → χ q = 0

theorem adj_self (p : Raw) : Adj p p := by simp [Adj]

def margin (W : ℕ) (p : Raw) : ℤ :=
  min (min (p.1-1) ((W:ℤ)-2-p.1)) (min (p.2-1) ((W:ℤ)-2-p.2))

theorem near_margin {p q : Raw} (h : Adj p q) (W : ℕ) :
    |margin W p - margin W q| ≤ 1 := by
  simp only [Adj,abs_le] at h ⊢
  unfold margin
  omega

theorem zero_margin {p q : Raw} {W : ℕ} (h : p ∉ square W) (e : Adj p q) :
    margin W q ≤ 0 := by
  rw [mem_square] at h
  simp only [Adj,abs_le] at e
  unfold margin
  omega

def ramp (η : ℝ) (x : ℤ) := max 0 (min 1 (x*η))

theorem ramp_near {η : ℝ} (he : 0 < η) {x y : ℤ} (h : |x-y| ≤ 1) :
    |ramp η x-ramp η y| ≤ η := by
  have p : |(x:ℝ)-y| ≤ 1 := by exact_mod_cast h
  have u : |(x:ℝ)*η-y*η| ≤ η := by
    rw [← sub_mul,abs_mul,abs_of_pos he]
    exact mul_le_of_le_one_left he.le p
  rw [abs_le] at u ⊢
  unfold ramp
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith


end
end DiamondDimerizationEntropy.Prism
