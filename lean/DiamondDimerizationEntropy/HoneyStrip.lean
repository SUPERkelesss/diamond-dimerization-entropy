module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyStrip.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyNorm
public import DiamondDimerizationEntropy.HoneyMatrix
public import DiamondDimerizationEntropy.HoneyBoard

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
noncomputable section
variable {n : ℕ}
 [NeZero n]

theorem full_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 2 ≤ n) :
    spectrum n a b ^ n ≤ fullSum n a b := by
  obtain ⟨z,x,e,ne,eq⟩ := spectrum_witness n a b
  rw [← e]
  exact power_lower _ _ (minor_lower hn ha hb) ne eq n

theorem full_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    fullSum n a b ≤ (2:ℝ)^n * (4*(1+1/b)*spectrum (n+2) a b)^n := by
  have hp : 0 < spectrum (n+2) a b := one_pos.trans_le (spectrum_one _ _ _)
  have hr : 0 ≤ 4*(1+1/b)*spectrum (n+2) a b := by positivity
  simpa [fullSum,Mask,Fintype.card_finset] using power_upper _ hr (row_bound (n:=n) ha hb) n

end

end DiamondDimerizationEntropy.Honey
