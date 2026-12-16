module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshShrink.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshEven

/-! Smoothing and scaling for the slow coordinate, with natural
bounds up to and including the bottom and top levels. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {T N m : ℕ} {σ : ℕ → Bool}
  {U : Flow G} {f : G → ℝ} {C r : ℝ}

theorem Free.bound (a : Free x y 1 σ T U) {k : ℕ} (h : k ≤ T) (p : G) :
    |U.b k p| ≤ 1 := by
  cases k with
  | zero => exact a.base _
  | succ k => exact (a.ok.bounds h p).1

theorem Sealed.scale (a : Sealed x y 1 σ T U) (hr : 0 ≤ r) (h : r ≤ 1) :
    Sealed x y 1 σ T (U.scale (1-r)) :=
  ⟨⟨a.div.scale _,(a.ok.scale h hr).admits (by positivity),scale_base a.base hr h⟩,
    fun p => by simp [Flow.scale,a.top]⟩

variable [Fintype G]

theorem Free.net_scale (a : Free x y 1 σ T U) (hr : 0 ≤ r) (h : r ≤ 1)
    (N : ℕ) (b : ∀ p, |f p| ≤ C) :
    net N U σ T f ≤ net N (U.scale (1-r)) σ T f + r*C := by
  unfold net
  linarith only [gain_scale b a.base hr,div_le_div_of_nonneg_right
    (a.ok.energy_scale hr h) (Nat.cast_nonneg (α := ℝ) N)]

def shrunk (m : ℕ) (y : G) (r : ℝ) (U : Flow G) :=
  (evenFlow m y U).scale (1-r)

omit [Fintype G] in
theorem shrunk_step (hm : 0 < m) (y : G) (hr : 0 ≤ r) (h : r ≤ 1)
    (b : ∀ p, |f p| ≤ 1) (p : G) :
    |(1-r)*symmetric m y f (p+y) - (1-r)*symmetric m y f p| ≤ 2/m := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr)).trans
    ((sym_step hm y b p).trans_eq (by ring))

omit [Fintype G] in
theorem shrunk_sealed (u : Sealed x y 1 σ T U) (hm : 0 < m) (hr : 0 ≤ r) (h : r ≤ 1) :
    Sealed x y 1 σ T (shrunk m y r U) := (u.evenFlow hm _).scale hr h

end
end DiamondDimerizationEntropy.Mesh
