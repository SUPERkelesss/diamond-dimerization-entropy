module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TorusRates.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.TorusCount
public import DiamondDimerizationEntropy.TraceNorm

/-! Normalize torus counts per vertex and recover the transfer norm
bound from an alternating trace at the same block height. -/

@[expose] public section
namespace DiamondDimerizationEntropy.TorusRates
open ColorVertex ClosedIce Layers TorusCount Real
open scoped Matrix.Norms.L2Operator
noncomputable section

def volume (Q : Type*) [Fintype Q] (r : ℕ) : ℝ :=
  2 * (Fintype.card Q : ℝ) * ((r : ℝ)+1)

theorem volume_pos (Q : Type*) [Fintype Q] [Nonempty Q] (r : ℕ) :
    0 < volume Q r := by
  unfold volume
  positivity

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (d : Offsets Q) (r : ℕ)

def cubicRate : ℝ := log (network (cubic d r)).count / volume Q r

def hexRate : ℝ := log (network (hexagonal d r)).count / (2*volume Q r)

def upper : ℝ := 2 * (Fintype.card Q : ℝ) * hexRate d r

theorem total_pos : 0 < (matrix d ^ (r+1)).trace := by
  rw [cubic_trace]
  exact Nat.cast_pos.mpr (cubic_pos d r)

variable [Nonempty Q]

omit [Nonempty Q] in
theorem lower_eq :
    log (matrix d ^ (r+1)).trace / volume Q r = cubicRate d r := by
  rw [cubic_trace,cubicRate]

theorem upper_eq :
    (log (Fintype.card (Mask Q)) + ↑(r+1 : ℕ)*upper d r)/volume Q r =
      hexRate d r + log 2/(2*((r : ℝ)+1)) := by
  rw [show Fintype.card (Mask Q) = 2 ^ Fintype.card Q by simp [Mask],
    Nat.cast_pow, log_pow]
  push_cast
  unfold upper volume
  field_simp
  ring

theorem norm_le : ‖matrix d‖ ≤ exp (upper d r) := by
  have h := TraceNorm.lower (matrix d) (r+1)
  rw [hexagonal_trace] at h
  have hp : 0 < ((network (hexagonal d r)).count : ℝ) := Nat.cast_pos.mpr (hexagonal_pos d r)
  apply le_of_pow_le_pow_left₀ (show 2*(r+1) ≠ 0 by omega) (exp_pos _).le
  apply h.trans
  rw [← exp_nat_mul, ← log_le_iff_le_exp hp]
  push_cast
  unfold upper hexRate volume
  apply le_of_eq
  field_simp

end
end DiamondDimerizationEntropy.TorusRates
