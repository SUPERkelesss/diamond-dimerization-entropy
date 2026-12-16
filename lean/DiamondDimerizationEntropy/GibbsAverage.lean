module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsAverage.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsBlock
public import DiamondDimerizationEntropy.GibbsExcess
public import DiamondDimerizationEntropy.GridTotals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def vol (n : ℕ) : ℝ := (cube 0 n).card

def pressure (n : ℕ) (h : Tilt) := freeLog (cube 0 n) h / vol n

def blockCost (d : ℕ) (h : Tilt) (v : Bits → ℝ) := localLog d h v / vol d

def weightLoss (h : Tilt) := cost h + 4*Real.log 2

theorem vol_pos (n : ℕ) : 0 < vol n := by
  rw [vol,card_cube]
  positivity

private theorem normalize {N d M E F G H L C t : ℝ} (hn : 0 < N) (hd : 0 < d)
    (he : H = C + 4*t) (bound : G ≤ d*(N*C + E*t - F) + M*(L - d*H)) :
    F/N + G/(d*N) ≤ (M/N)*(L/d) + (1-M/N)*H + ((E-4*N)/N)*t := by
  field_simp
  rw [he] at bound ⊢
  linarith only [bound]

theorem average_log (N d : ℕ) (hn : d ≤ N) (h : Tilt) (v : Bits → ℝ) :
    pressure N h + (∑ o ∈ cube 0 (N-d), expectation diamond (cube 0 N) h
      (fun X => v (piece d o X))) / (vol d * vol N) ≤
      (vol (N-d)/vol N) * blockCost d h v + (1-vol (N-d)/vol N)*weightLoss h +
      ((((edges diamond (cube 0 N)).card:ℝ)-4*vol N)/vol N)*Real.log 2 := by
  let A := vol N*cost h + (edges diamond (cube 0 N)).card*Real.log 2 - freeLog (cube 0 N) h
  let B := localLog d h v - vol d * weightLoss h
  let g := fun o => expectation diamond (cube 0 N) h (fun X => v (piece d o X))
  have bound : ∑ o ∈ cube 0 (N-d), g o ≤ vol d*A + vol (N-d)*B := by
    rw [show vol d = (2*(d:ℝ)+1)^3 by rw [vol,card_cube]; push_cast; rfl]
    refine hue_linear d _ g A B ?_
    intro T ht dis
    have sub : ∀ o ∈ T, cube o d ⊆ cube 0 N := fun o ho => cube_inside N d hn o (ht ho)
    have e := block_log sub dis h v
    rw [spare_cast sub dis] at e
    unfold A B g weightLoss vol
    linarith only [e]
  exact normalize (vol_pos N) (vol_pos d) (show weightLoss h = cost h + 4*Real.log 2 from rfl) bound

end
end DiamondDimerizationEntropy.PairGraph
