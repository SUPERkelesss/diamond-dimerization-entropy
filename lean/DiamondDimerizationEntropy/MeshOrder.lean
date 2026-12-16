module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshOrder.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSupport

/-! Testing the two supporting inequalities at the join and meet
of the adjusted potentials. Only one stack is needed here. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {U V : Flow G}
  {N T d : ℕ} [NeZero N] {σ : ℕ → Bool} {f g : G → ℝ} {C η : ℝ} {q : Penalty G}

theorem Rules.response {s : Bool} (a : Rules N x y T C η)
    (h : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T f q.cost U)
    (k : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T g q.cost V)
    (b : Budget N x y C (f-q.grad (U.b 0))) (c : Budget N x y C (g-q.grad (V.b 0))) :
    dot (fun i => max ((g-q.grad (V.b 0)) i - (f-q.grad (U.b 0)) i) 0) (U.b 0 - V.b 0) ≤ η := by
  let p := f - q.grad (U.b 0)
  let r := g - q.grad (V.b 0)
  let z := fun i => max (r i - p i) 0
  have h₁ : (p ⊔ r)-p = z := by
    funext i
    simp only [Pi.sub_apply,Pi.sup_apply,z,max_def]
    split_ifs <;> linarith
  have h₂ : (p ⊓ r)-r = -z := by
    funext i
    simp only [Pi.sub_apply,Pi.inf_apply,Pi.neg_apply,z,min_def,max_def]
    split_ifs <;> linarith
  have g₁ := h.derivative (p ⊔ r)
  have g₂ := k.derivative (p ⊓ r)
  dsimp only at g₁ g₂
  rw [h₁] at g₁
  rw [h₂, show dot (-z) (V.b 0) = -dot z (V.b 0) by
    simp only [dot,Pi.neg_apply,neg_mul,expect_neg_distrib]] at g₂
  change dot z (U.b 0 - V.b 0) ≤ η
  rw [dot_sub]
  linarith only [g₁,g₂,a.sub s b c]

omit [NeZero N] in
theorem Sealed.diff_mean {c : ℝ} {τ : ℕ → Bool} (h : Sealed x y c σ T U)
    (k : Sealed x y c τ T V) : (𝔼 p, (U.b 0 - V.b 0) p) = 0 := by
  simp only [Pi.sub_apply,expect_sub_distrib,h.mass (Nat.zero_le T),k.mass (Nat.zero_le T),sub_zero]

end
end DiamondDimerizationEntropy.Mesh
