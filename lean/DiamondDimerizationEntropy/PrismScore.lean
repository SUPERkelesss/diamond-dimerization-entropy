module

public import DiamondDimerizationEntropy.PrismMean

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
noncomputable def score (H W : ℕ) (g : Raw → ℝ) (A : Rows) (f : ℕ → Raw → ℝ) :=
  reward W g A - total H W f

end DiamondDimerizationEntropy.Prism
