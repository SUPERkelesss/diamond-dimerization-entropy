module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowReward.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowRegular
public import DiamondDimerizationEntropy.MeshEven

/-! Two independent smoothing scales for the slow variable. Washing the
test over l blocks permits subsequent smoothing of the optimizer over
R blocks with a reward loss bounded by a constant times R²/l. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N T l R : ℕ} [NeZero L] [NeZero N] {σ : ℕ → Bool}
  {c g : ℝ} {U : Flow (Space L N)}

def raw (L N : ℕ) (c g : ℝ) : Space L N → ℝ :=
  vertical N (ramp (edge L N) (L*c) (g/N))

theorem data_eq (L N l : ℕ) (c g : ℝ) :
    data L N l c g = running (l*N) (Y L N) (raw L N c g) := by
  funext p
  simp [data,signal,vertical,washed,running,raw,Y,north,nsmul_eq_mul]

theorem raw_variation (L N : ℕ) [NeZero L] [NeZero N] (c g : ℝ) :
    gap (slide (Y L N) (raw L N c g)) (raw L N c g) ≤ 5*(|c|+|g|)/N := by
  have e := vertical_slide (M := L*N) N (ramp (edge L N) (L*c) (g/N)) 1
  rw [one_smul,Nat.cast_one] at e
  rw [raw,e,vertical_gap]
  have s := ramp_shift (M := L*N) (w := edge L N) (A := L*c) (v := g/N) 1
  rw [Nat.cast_one,Nat.cast_one,mul_one,amp,abs_div,abs_of_pos (res_pos N),Nat.cast_mul] at s
  refine s.trans ?_
  have := res_pos L
  have := res_pos N
  field_simp
  linarith only [abs_nonneg c]

theorem smooth_value (a : Sealed (X L N) (Y L N) 1 σ T U)
    (hl : 0 < l) (hr : 0 < R) (c g : ℝ) :
    net N U σ T (data L N l c g) ≤
      net N (evenFlow (R*N) (Y L N) U) σ T (data L N l c g) +
        5*(|c|+|g|)*R*R/l := by
  rw [data_eq]
  apply (even_value N a (Nat.mul_pos hr (NeZero.pos N)) (Nat.mul_pos hl (NeZero.pos N))
    (raw_variation L N c g)).trans_eq
  congr 1
  push_cast
  have := res_pos N
  field_simp

theorem data_ramp_gap (L N : ℕ) [NeZero L] [NeZero N] (hl : 0 < l) (c g : ℝ) :
    gap (data L N l c g) (raw L N c g) ≤ 5*(|c|+|g|)*l := by
  rw [data_eq]
  refine (running_gap (Nat.mul_pos hl (NeZero.pos N)) (Y L N) _).trans
    ((mul_le_mul_of_nonneg_left (raw_variation L N c g) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [Nat.cast_mul]
  have := res_pos N
  field_simp

end
end DiamondDimerizationEntropy.Slow
