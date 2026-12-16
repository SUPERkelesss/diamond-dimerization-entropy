module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismCut.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismTaper

/-! Exact discrete divergence correction of the lateral cutoff.
The vertical error is a sum from the current layer to the top.
It cancels from the V equation and telescopes in the U equation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter
open PairGraph (domain Tilt)
noncomputable section

structure Trial (σ : ℕ → Bool) (H P : ℕ) (A : Rows) : Prop where
  ok : ∀ k p b, A k p b ∈ domain
  cycle : ∀ k, Cycle P (A k)
  hor : ∀ k p (j : Fin 3), A k p false j.castSucc = A k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k p, A k p false 3 = A (k+1) p true 3
  end_eq : ∀ k ≥ H, ∀ p b j, A k p b j = 1/4
  margin : ∃ δ > 0, ∀ k p b j, |A k p b j - 1/2| ≤ 1/2-δ

def incomingChange (σ : ℕ → Bool) (A : Rows) (χ : Raw → ℝ) (k : ℕ) (p : Raw) (j : Fin 3) :=
  (χ p - χ (p-hop (σ k) j)) * (A k p true j.castSucc - 1/4)

def adjust (σ : ℕ → Bool) (H : ℕ) (A : Rows) (χ : Raw → ℝ) (k : ℕ) (p : Raw) :=
  ∑ i ∈ Ico k H, (incomingChange σ A χ i p 1 + incomingChange σ A χ i p 2)

def shrink (w x : ℝ) := 1/4 + w*(x-1/4)

def cut (σ : ℕ → Bool) (H : ℕ) (A : Rows) (χ : Raw → ℝ) : Rows := fun k p b =>
  let w (j : Fin 3) := if b then χ (p-hop (σ k) j) else χ p
  ![shrink (χ p) (A k p b 0) - adjust σ H A χ (k+1) p,
    shrink (w 1) (A k p b 1),shrink (w 2) (A k p b 2),
    shrink (χ p) (A k p b 3) + adjust σ H A χ (if b then k else k+1) p]

variable {H P W : ℕ} {S : Finset Raw} {η : ℝ} {σ : ℕ → Bool}
  {A : Rows} {χ : Raw → ℝ}

theorem adjust_zero {p : Raw} (e : ∀ q, Adj p q → χ q = χ p) (k : ℕ) :
    adjust σ H A χ k p = 0 := by
  apply sum_eq_zero
  intro i _
  simp only [incomingChange,e _ (adj_prev _ _ _),sub_self,zero_mul,add_zero]

theorem cut_const {p : Raw} {c : ℝ} (e : ∀ q, Adj p q → χ q = c) (k : ℕ) (b j) :
    cut σ H A χ k p b j = shrink c (A k p b j) := by
  have a : ∀ q, Adj p q → χ q = χ p := fun q h => (e q h).trans (e p (adj_self p)).symm
  cases b <;> fin_cases j <;>
    simp [cut,adjust_zero a,e _ (adj_prev _ _ _),e _ (adj_self p)]


end
end DiamondDimerizationEntropy.Prism
