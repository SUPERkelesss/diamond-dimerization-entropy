module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshStability.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshDrift

/-! Comparing arbitrary potentials by a third maximizer at the
pointwise maximum. The bound only sees the fraction of sites at
which the potentials differ. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq I] {π : G → I}
  {f g : G → ℝ} {N d T : ℕ} {σ : ℕ → Bool} {x y : G} {U V : Flow G}
  {C D r δ η : ℝ}

def Blocks (N : ℕ) (x y : G) (D : ℝ) (π : G → I) :=
  ∀ b : G → ℝ, (∀ p, |b p| ≤ 1) → Budget N x y D (project π b)

theorem Blocks.budget (a : Blocks N x y D π) (hr : 0 ≤ r) (b : Budget N x y C f)
    (hu : ∀ p, |U.b 0 p| ≤ 1) : Budget N x y (C+2*r*D)
      (f-(regularizer π r hr).grad (U.b 0)) := by
  have e := b.add ((a (U.b 0) hu).scale (-(2*r)))
  rw [abs_neg,abs_of_nonneg (show 0 ≤ 2*r by positivity)] at e
  convert e using 1
  funext p
  rw [Pi.sub_apply,regularizer_grad,Pi.add_apply,neg_mul,sub_eq_add_neg]

variable [NeZero N]

theorem Rules.ordered {s : Bool} (a : Rules N x y T (C+2*r*D) η)
    (h : Blocks N x y D π) (hr : 0 < r) (b : Budget N x y C f) (c : Budget N x y C g)
    (u : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T f (regularizer π r hr.le).cost U)
    (v : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T g (regularizer π r hr.le).cost V)
    (hfg : g ≤ f) (δ : ℝ) :
    r*δ*gap (project π (U.b 0)) (project π (V.b 0)) ≤ r*δ^2 + η + 8*r*extent f g := by
  have e := a.response u v (h.budget hr.le b u.1.base) (h.budget hr.le c v.1.base)
  simp only [Pi.sub_apply,regularizer_grad] at e
  exact project_drift hr hfg u.1.base v.1.base (u.1.diff_mean v.1) e

theorem Rules.stable {s : Bool} (a : Rules N x y T (2*C+2*r*D) η)
    (h : Blocks N x y D π) (hr : 0 < r) (b : Budget N x y C f) (c : Budget N x y C g)
    (u : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T f (regularizer π r hr.le).cost U)
    (v : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T g (regularizer π r hr.le).cost V)
    (hδ : 0 < δ) :
    r*δ*gap (project π (U.b 0)) (project π (V.b 0)) ≤
      2*(r*δ^2 + η + 8*r*extent f g) := by
  obtain ⟨W,w⟩ := maximize N x y (DiamondDimerizationEntropy.Blocks.axis s) T (f ⊔ g) (regularizer π r hr.le).cont
  have z : C ≤ 2*C := by linarith only [(abs_nonneg _).trans (b.size 0)]
  have m : Budget N x y (2*C) (f ⊔ g) := (b.max c).mono (by linarith)
  have e₁ := a.ordered h hr m (b.mono z) w u le_sup_left δ
  have e₂ := a.ordered h hr m (c.mono z) w v le_sup_right δ
  have l (p) : changed (f ⊔ g) f p ≤ changed f g p ∧
      changed (f ⊔ g) g p ≤ changed f g p := by
    simp only [changed,Pi.sup_apply,max_def]
    by_cases e : f p = g p
    · simp [e]
    simp [e]
    split_ifs <;> norm_num
  have l₁ : extent (f ⊔ g) f ≤ extent f g := expect_le_expect fun p _ => (l p).1
  have l₂ : extent (f ⊔ g) g ≤ extent f g := expect_le_expect fun p _ => (l p).2
  rw [gap_comm] at e₁
  have t := gap_triangle (project π (U.b 0)) (project π (W.b 0)) (project π (V.b 0))
  linarith only [e₁,e₂,mul_le_mul_of_nonneg_left t (mul_pos hr hδ).le,
    mul_le_mul_of_nonneg_left l₁ hr.le,mul_le_mul_of_nonneg_left l₂ hr.le]

end
end DiamondDimerizationEntropy.Mesh
