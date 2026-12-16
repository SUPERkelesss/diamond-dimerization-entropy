module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowRegular.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowSignal

/-! Uniform L¹ translation modulus for the block profile, for any
regularized optimal field on a homogeneous stack. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N l d T : ℕ} [NeZero L] [NeZero N] {σ : ℕ → Bool}
  {r c g δ η : ℝ} {U : Flow (Space L N)}

def reference (L N l T d : ℕ) [NeZero L] [NeZero N] (σ : ℕ → Bool)
    (c g r : ℝ) (hr : 0 ≤ r) (U : Flow (Space L N)) :=
  Wins N (X L N) (Y L N) (stretch d σ) T (data L N l c g)
    (regularizer (part N) r hr).cost U

theorem exists_reference (L N l T d : ℕ) [NeZero L] [NeZero N] (σ : ℕ → Bool)
    (c g r : ℝ) (hr : 0 ≤ r) :
    ∃ U, reference L N l T d σ c g r hr U :=
  maximize _ _ _ _ _ _ (regularizer _ _ _).cont

theorem reference.bound {hr : 0 ≤ r} (a : reference L N l T d σ c g r hr U) :
    optimum N (X L N) (Y L N) (stretch d σ) T (data L N l c g) ≤
      net N U (stretch d σ) T (data L N l c g) + r := by
  apply optimum_le
  intro V v
  have e := a.2 V v
  linarith only [e,(regularizer_bound (part N) hr a.1.base).1,
    (regularizer_bound (part N) hr v.base).2]

theorem reference.shift {s : Bool} {hr : 0 < r} (u : reference L N l T d (DiamondDimerizationEntropy.Blocks.axis s) c g r hr.le U)
    (a : Rules N (X L N) (Y L N) T (2*size L c g+2*r*2) η)
    (hl : 0 < l) {j : ℕ} (hj : j ≤ L) (hδ : 0 < δ) :
    gap (slide (j:ZMod L) (profile (U.b 0))) (profile (U.b 0)) ≤
      2*δ + 2*η/(r*δ) + 32*((j:ℝ)+l)/(L*δ) := by
  have b := (data_budget (L := L) (N := N) hl c g).mono (D := size L c g)
    (by unfold size; linarith only [show 0 ≤ (L:ℝ)*(|c|+|g|) by positivity])
  have s := translates a hr b u j (shifted_budget hl hj c g) hδ
  have t := mul_le_mul_of_nonneg_left (data_extent (L := L) (N := N) hl c g j) hr.le
  apply (mul_le_mul_iff_right₀ (mul_pos hr hδ)).mp
  rw [mul_add (r*δ),mul_add (r*δ),mul_div_cancel₀ _ (mul_pos hr hδ).ne',
    show r*δ*(32*((j:ℝ)+l)/(L*δ)) = 16*r*(2*((j:ℝ)+l)/L) by field_simp; ring]
  linarith only [s,t]

theorem reference.trace_integral {hr : 0 ≤ r} (a : reference L N l T d σ c g r hr U) :
    (𝔼 i, profile (U.b 0) i) = 0 := by
  unfold profile
  rw [← avg_blocks (U.b 0)]
  exact a.1.mass (Nat.zero_le _)

end
end DiamondDimerizationEntropy.Slow
