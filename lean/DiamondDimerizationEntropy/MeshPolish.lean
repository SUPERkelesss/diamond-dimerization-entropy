module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshPolish.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshVariation

/-! An approximation uniform over potentials with a fixed total
variation budget, using a square of translates. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {f g : G → ℝ}
  {C η : ℝ} {N L : ℕ}

omit [AddCommGroup G] in
theorem inf_gap (f g f' g' : G → ℝ) :
    gap (f ⊓ g) (f' ⊓ g') ≤ gap f f' + gap g g' := by
  simp only [gap,← expect_add_distrib,Pi.inf_apply]
  exact expect_le_expect fun _ _ => inf_contract (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))

omit [AddCommGroup G] in
theorem sup_gap (f g f' g' : G → ℝ) :
    gap (f ⊔ g) (f' ⊔ g') ≤ gap f f' + gap g g' := by
  simp only [gap,← expect_add_distrib,Pi.sup_apply]
  exact expect_le_expect fun _ _ => sup_contract (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))

theorem Budget.fine {l : ℕ} (a : Budget N x y C f) (hl : 0 < l) :
    Grad x y (2*C/l) (polish l x y f) := by
  intro p v hv
  unfold polish
  rcases hv with rfl|rfl
  · exact running_step hl _ (running_bound hl _ a.size) _
  rw [running_comm]
  exact running_step hl _ (running_bound hl _ a.size) _

def CanPolish (L N : ℕ) [NeZero L] (C D η : ℝ) :=
  ∀ [NeZero N] {f : Space L N → ℝ}, Budget N (X L N) (Y L N) C f →
    ∃ g, Test L N D (field N g) ∧ gap f g ≤ η

theorem approximation (L : ℕ) [NeZero L] (hc : 0 ≤ C) (he : 0 < η) :
    ∃ D ≥ 0, ∀ᶠ N in atTop, CanPolish L N C D η := by
  obtain ⟨k,hk,e⟩ := choose_radius hc he
  let D := C + 4*k*C
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [eventually_ge_atTop k] with N hn
  intro inst f a
  let l := N/k
  obtain ⟨hl,_,_,b⟩ := radius hk hn
  refine ⟨polish l (X L N) (Y L N) f,⟨?_,?_⟩,?_⟩
  · intro p
    rw [field,abs_mul,abs_of_pos (res_pos N)]
    exact mul_le_mul_of_nonneg_left ((running_bound hl _ (running_bound hl _ a.size) p).trans
      (le_add_of_nonneg_right (by positivity))) (res_pos N).le
  · intro p v hv
    rw [field,field,← mul_sub,abs_mul,abs_of_pos (res_pos N)]
    apply (mul_le_mul_of_nonneg_left (a.fine hl p v hv) (res_pos N).le).trans
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hl : 0 < (l:ℝ))]
    unfold D l
    linarith only [mul_le_mul_of_nonneg_right b hc,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (N/k)) hc]
  rw [gap_comm,← mul_le_mul_iff_right₀ (res_pos N)]
  apply (polish_error hl a).trans
  linarith only [hc,e N hn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (N/k)) hc]

end
end DiamondDimerizationEntropy.Mesh
