module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshUnits.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSubmod

/-! Macroscopic units for potentials, objectives and prices. There
are N lattice steps per unit of height. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {T N : ℕ}
  {σ : ℕ → Bool} {U : Flow G} {f g : G → ℝ} {C u : ℝ}

def field (N : ℕ) (f : G → ℝ) := fun z => (N:ℝ) * f z

def net (N : ℕ) (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :=
  gain U f - energy U σ T / N

def optimum (N : ℕ) (x y : G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :=
  price x y σ T (field N f) / N

def gap (f g : G → ℝ) := 𝔼 z, |f z - g z|

omit [AddCommGroup G] in
theorem gap_comm (f g : G → ℝ) : gap f g = gap g f :=
  expect_congr rfl fun _ _ => abs_sub_comm _ _

omit [AddCommGroup G] in
theorem gap_triangle (f g h : G → ℝ) : gap f h ≤ gap f g + gap g h := by
  rw [gap,gap,gap,← expect_add_distrib]
  exact expect_le_expect fun _ _ => abs_sub_le _ _ _

omit [AddCommGroup G] in
theorem gap_nonneg (f g : G → ℝ) : 0 ≤ gap f g := expect_nonneg fun _ _ => abs_nonneg _

variable [NeZero N]

theorem res_pos (N : ℕ) [NeZero N] : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)

omit [AddCommGroup G] in
theorem net_eq (N : ℕ) [NeZero N] (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :
    net N U σ T f = U.value σ T (field N f) / N := by
  rw [net,value_eq,sub_div]
  have h : gain U (field N f) = N * gain U f := by
    simp only [gain,field,mul_expect,mul_assoc]
  rw [h,mul_div_cancel_left₀ _ (res_pos N).ne']

theorem Sealed.le_optimum (a : Sealed x y 1 σ T U) (N : ℕ) [NeZero N] (f : G → ℝ) :
    net N U σ T f ≤ optimum N x y σ T f := by
  rw [net_eq]
  exact div_le_div_of_nonneg_right (a.le_price _) (res_pos N).le

theorem near_optimum (N : ℕ) [NeZero N] (x y : G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ)
    (h : 0 < u) : ∃ U, Sealed x y 1 σ T U ∧ optimum N x y σ T f ≤ net N U σ T f + u := by
  obtain ⟨U,a,e⟩ := near_price x y σ T (field N f) (mul_pos h (res_pos N))
  refine ⟨U,a,?_⟩
  rw [optimum,net_eq]
  exact (div_le_div_of_nonneg_right e (res_pos N).le).trans_eq
    (by rw [add_div,mul_div_cancel_right₀ _ (res_pos N).ne'])

theorem optimum_le (h : ∀ V, Sealed x y 1 σ T V → net N V σ T f ≤ u) :
    optimum N x y σ T f ≤ u := by
  rw [optimum,div_le_iff₀ (res_pos N)]
  apply price_le
  intro V v
  exact (div_le_iff₀ (res_pos N)).mp ((net_eq N V σ T f) ▸ h V v)

theorem optimum_lip (N : ℕ) [NeZero N] (x y : G) (σ : ℕ → Bool) (T : ℕ) (f g : G → ℝ) :
    |optimum N x y σ T f - optimum N x y σ T g| ≤ gap f g := by
  rw [optimum,optimum,← sub_div,abs_div,abs_of_pos (res_pos N)]
  refine (div_le_div_of_nonneg_right (price_lip x y σ T (field N f) (field N g))
    (Nat.cast_nonneg _)).trans ?_
  simp only [field,← mul_sub,abs_mul,abs_of_pos (res_pos N),← mul_expect]
  rw [mul_div_cancel_left₀ _ (res_pos N).ne']
  exact le_rfl

end
end DiamondDimerizationEntropy.Mesh
