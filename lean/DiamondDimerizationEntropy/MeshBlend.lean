module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshBlend.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshRules

/-! Feasible flows on one stack form a convex set. Mixing gives an
affine bottom trace and a concave net objective. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {T : ℕ} {σ : ℕ → Bool} {U V : Flow G}
  {r : ℝ}

def chord (r : ℝ) (u v : G → ℝ) := fun p => (1-r)*u p + r*v p

def blend (r : ℝ) (U V : Flow G) : Flow G where
  b k := chord r (U.b k) (V.b k)
  j k := chord r (U.j k) (V.j k)
  q k := chord r (U.q k) (V.q k)

omit [AddCommGroup G] in
theorem row_blend (r : ℝ) (U V : Flow G) (σ : ℕ → Bool) (k : ℕ) (p : G) :
    (blend r U V).row σ k p = PairGraph.mix (1-r) r (U.row σ k p) (V.row σ k p) :=
  marks_mix _ _ _ _ _ _ _ _

theorem Sealed.blend (a : Sealed x y 1 σ T U) (b : Sealed x y 1 σ T V)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : Sealed x y 1 σ T (Mesh.blend r U V) := by
  refine ⟨⟨?_,?_,?_⟩,fun p => by simp [Mesh.blend,chord,a.top,b.top]⟩
  · intro k hk p
    simp only [Mesh.blend,chord,a.div k hk,b.div k hk,diff]
    ring
  · intro k hk p
    rw [row_blend]
    exact PairGraph.mix_mem (a.ok k hk p) (b.ok k hk p) (sub_nonneg.mpr hr') hr (by ring)
  intro p
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hr')]
  exact (add_le_add (mul_le_mul_of_nonneg_left (a.base p) (sub_nonneg.mpr hr'))
    (mul_le_mul_of_nonneg_left (b.base p) hr)).trans_eq (by ring)

theorem charge_mix {a b : Tilt} (ha : a ∈ domain) (hb : b ∈ domain)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    charge (PairGraph.mix (1-r) r a b) ≤ (1-r)*charge a + r*charge b := by
  unfold charge
  linarith only [PairGraph.entropy_mix ha hb (sub_nonneg.mpr hr') hr (by ring)]

variable [Fintype G]

omit [AddCommGroup G] in
theorem blend_energy (a : U.Admits σ T) (b : V.Admits σ T) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    energy (blend r U V) σ T ≤ (1-r)*energy U σ T + r*energy V σ T := by
  simp only [energy,mul_sum,← sum_add_distrib,mul_expect,← expect_add_distrib,row_blend]
  exact sum_le_sum fun k hk => expect_le_expect fun p _ =>
    charge_mix (a k (mem_range.mp hk) p) (b k (mem_range.mp hk) p) hr hr'

omit [AddCommGroup G] in
theorem blend_gain (U V : Flow G) (f : G → ℝ) (r : ℝ) :
    gain (blend r U V) f = (1-r)*gain U f + r*gain V f := by
  rw [gain,gain,gain,mul_expect,mul_expect,← expect_add_distrib]
  refine expect_congr rfl fun p _ => ?_
  simp only [blend,chord]
  ring

omit [AddCommGroup G] in
theorem blend_net (N : ℕ) (a : U.Admits σ T) (b : V.Admits σ T)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (f : G → ℝ) :
    (1-r)*net N U σ T f + r*net N V σ T f ≤ net N (blend r U V) σ T f := by
  unfold net
  rw [blend_gain]
  have l := div_le_div_of_nonneg_right (blend_energy a b hr hr') (Nat.cast_nonneg (α := ℝ) N)
  rw [add_div,mul_div_assoc,mul_div_assoc r] at l
  linarith only [l]

end
end DiamondDimerizationEntropy.Mesh
