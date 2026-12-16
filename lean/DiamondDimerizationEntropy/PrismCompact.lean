module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismCompact.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismDrift

/-! Periodic raw rows with free top. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Topology
open PairGraph (domain Tilt compact_domain)
open scoped BigOperators
noncomputable section

structure Torus (σ : ℕ → Bool) (H P : ℕ) (U : Rows) : Prop where
  ok : ∀ k p b, U k p b ∈ domain
  cycle : ∀ k, Cycle P (U k)
  hor : ∀ k < H, ∀ p (j : Fin 3), U k p false j.castSucc = U k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k, k+1 < H → ∀ p, U k p false 3 = U (k+1) p true 3

variable {H P m W : ℕ} {σ : ℕ → Bool} {A U : Rows}

theorem Torus.valid (h : Torus σ H P U) (W : ℕ) : Valid σ H W U :=
  ⟨fun _ _ _ _ _ => h.ok _ _ _,fun k hk p _ j _ => h.hor k hk p j,
    fun k hk p _ => h.ver k hk p⟩


end
end DiamondDimerizationEntropy.Prism
