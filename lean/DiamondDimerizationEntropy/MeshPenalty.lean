module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshPenalty.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshMaximum

/-! Quadratic penalties on the bottom trace. The remainder along
each chord is nonnegative and of second order, so a maximizer has
an exact linear supporting potential. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [Fintype G]

def dot (g b : G → ℝ) := 𝔼 p, g p * b p

theorem dot_sub (g b c : G → ℝ) : dot g (b-c) = dot g b - dot g c := by
  simp only [dot,Pi.sub_apply,mul_sub,expect_sub_distrib]

theorem dot_add_left (g h b : G → ℝ) : dot (g+h) b = dot g b + dot h b := by
  simp only [dot,Pi.add_apply,add_mul,expect_add_distrib]

theorem dot_scale (r : ℝ) (g b : G → ℝ) : dot (fun p => r*g p) b = r*dot g b := by
  simp only [dot,mul_assoc,mul_expect]

structure Penalty (G : Type) [Fintype G] where
  cost : (G → ℝ) → ℝ
  grad : (G → ℝ) → G → ℝ
  cont : Continuous cost
  quad : ∀ u v, ∃ D ≥ 0, ∀ r : ℝ, cost (chord r u v) =
    cost u + r*dot (grad u) (v-u) + r^2*D

namespace Penalty

def plus (p q : Penalty G) : Penalty G where
  cost b := p.cost b + q.cost b
  grad b := p.grad b + q.grad b
  cont := p.cont.add q.cont
  quad u v := by
    obtain ⟨d,hd,e⟩ := p.quad u v
    obtain ⟨l,hl,k⟩ := q.quad u v
    refine ⟨d+l,add_nonneg hd hl,fun r => ?_⟩
    rw [e,k,dot_add_left]
    ring

def times (p : Penalty G) {r : ℝ} (hr : 0 ≤ r) : Penalty G where
  cost b := r*p.cost b
  grad b i := r*p.grad b i
  cont := continuous_const.mul p.cont
  quad u v := by
    obtain ⟨d,hd,e⟩ := p.quad u v
    refine ⟨r*d,mul_nonneg hr hd,fun t => ?_⟩
    rw [e,dot_scale]
    ring

theorem minor (q : Penalty G) (u v : G → ℝ) :
    q.cost u + dot (q.grad u) (v-u) ≤ q.cost v := by
  obtain ⟨D,hD,e⟩ := q.quad u v
  have a : chord 1 u v = v := by funext p; simp [chord]
  have b := e 1
  rw [a] at b
  linarith only [b,hD]

end Penalty

theorem net_adjust (N : ℕ) (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (f g : G → ℝ) :
    net N U σ T (f-g) = net N U σ T f - dot g (U.b 0) := by
  simp only [net,gain,dot,Pi.sub_apply,sub_mul,expect_sub_distrib]
  ring

theorem net_diff (N : ℕ) (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (f g : G → ℝ) :
    net N U σ T f - net N U σ T g = dot (f-g) (U.b 0) := by
  simp only [net,gain,dot,Pi.sub_apply,sub_mul,expect_sub_distrib]
  ring

end
end DiamondDimerizationEntropy.Mesh
