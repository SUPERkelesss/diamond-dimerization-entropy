module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshWeight.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshTorus

/-! Weighted means of diamond flows. The mass is normalized with
respect to counting probability on the index set. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (Tilt entropy domain work bulkP le_entropy entropy_le)
open scoped BigOperators
noncomputable section

variable {ι : Type} {s : Finset ι} {w : ι → ℝ} {a : ι → Tilt}

structure Weights (s : Finset ι) (w : ι → ℝ) : Prop where
  pos : ∀ i ∈ s, 0 ≤ w i
  one : (𝔼 i ∈ s, w i) = 1

def weighted (s : Finset ι) (w : ι → ℝ) (a : ι → Tilt) : Tilt :=
  fun j => 𝔼 i ∈ s, w i * a i j

namespace Weights
variable (hw : Weights s w)

include hw in
theorem scalar {g : ι → ℝ} {C : ℝ} (h : ∀ i ∈ s, g i ≤ C) :
    (𝔼 i ∈ s, w i * g i) ≤ C := by
  refine (expect_le_expect fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw.pos i hi)).trans_eq ?_
  rw [← expect_mul,hw.one,one_mul]

include hw in
theorem diff {f g : ι → ℝ} {ε : ℝ} (h : ∀ i ∈ s, |f i - g i| ≤ ε) :
    |(𝔼 i ∈ s, w i * f i) - 𝔼 i ∈ s, w i * g i| ≤ ε := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ((expect_congr rfl fun i hi => ?_).trans_le
    (hw.scalar (g := fun i => |f i-g i|) h))
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw.pos _ hi)]

include hw in
theorem mem (ha : ∀ i ∈ s, a i ∈ domain) : weighted s w a ∈ domain := by
  constructor
  · intro j
    exact ⟨expect_nonneg fun i hi => mul_nonneg (hw.pos i hi) ((ha i hi).1 j).1,
      hw.scalar fun i hi => ((ha i hi).1 j).2⟩
  simp only [weighted,← expect_sum_comm,← mul_sum]
  exact (expect_congr rfl fun i hi => congrArg (w i * ·) (ha i hi).2).trans
    (by rw [← expect_mul,hw.one,one_mul])

include hw in
theorem convex (ha : ∀ i ∈ s, a i ∈ domain) :
    charge (weighted s w a) ≤ 𝔼 i ∈ s, w i * charge (a i) := by
  simp only [charge,mul_sub,expect_sub_distrib,← expect_mul _ w (bulkP 0),hw.one,one_mul]
  apply sub_le_sub_left
  apply le_entropy
  intro L
  have h := expect_le_expect fun i hi => mul_le_mul_of_nonneg_left (entropy_le (ha i hi) L)
    (hw.pos i hi)
  simp only [work,weighted,mul_expect,← expect_sum_comm] at h ⊢
  refine h.trans_eq ?_
  simp only [mul_sub,expect_sub_distrib,← expect_mul _ w (bulkP L),hw.one,one_mul,mul_sum]
  exact congrArg (fun z : ℝ => bulkP L - z) (expect_congr rfl fun i _ =>
    sum_congr rfl fun j _ => mul_left_comm (w i) (L j) (a i j))

end Weights

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {K : G → ℝ} {ε : ℝ}

structure Kernel (x y : G) (ε : ℝ) (K : G → ℝ) : Prop where
  pos : ∀ z, 0 ≤ K z
  one : (𝔼 z, K z) = 1
  lip : ∀ z v, v = x ∨ v = y → |K (z+v)-K z| ≤ ε

theorem Kernel.left (h : Kernel x y ε K) (z : G) : (𝔼 u, K (z-u)) = 1 :=
  (Fintype.expect_equiv (Equiv.subLeft z) _ K (fun _ => rfl)).trans h.one

theorem Kernel.right (h : Kernel x y ε K) (z : G) : (𝔼 u, K (u-z)) = 1 :=
  (Fintype.expect_equiv (Equiv.subRight z) _ K (fun _ => rfl)).trans h.one

theorem Kernel.chart {P : ℕ} (h : Kernel x y ε K) (c : Chart x y P) (hp : 0 < P)
    (σ : ℕ → Bool) (k : ℕ) (z : G) :
    Weights (square P) (fun p => K (z-coord x y σ k p)) where
  pos _ _ := h.pos _
  one := (c.mean hp σ k (fun u => K (z-u))).trans (h.left z)

end
end DiamondDimerizationEntropy.Mesh
