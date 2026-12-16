module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DiamondSlice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DiamondExcess
/-! A uniform vertical trace estimate. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DiamondBackground
open PairGraph Set Filter
noncomputable section

def Controls (δ ε d : ℝ) : Prop :=
  ∀ b : ℝ, |b| ≤ 1/4 → ∀ g : ℝ, |g| < δ → ∀ ξ, Supports b g ξ → ∀ a ∈ domain,
    |a 3 - 1/4 - b| ≤ ε + excess b g ξ a / d

theorem vertical_control : ∃ δ > 0, ∀ ε > 0, ∃ d > 0, Controls δ ε d := by
  obtain ⟨δ,hδ,gap⟩ := uniform_gap
  refine ⟨δ,hδ,fun ε he => ?_⟩
  obtain ⟨d,hd,h⟩ := gap ε he
  refine ⟨d,hd,?_⟩
  intro b hb g hg ξ hs a ha
  rcases lt_or_ge (dist (reference b g) a) ε with lt|ge
  · have l := (dist_le_pi_dist (reference b g) a 3).trans_lt lt
    rw [dist_comm,Real.dist_eq] at l
    change |a 3 - (1/4+b)| < ε at l
    rw [← sub_add_eq_sub_sub]
    exact l.le.trans (le_add_of_nonneg_right (div_nonneg (excess_nonneg hs ha) hd.le))
  have e : 1 ≤ excess b g ξ a / d := (one_le_div hd).mpr (h b hb g hg ξ hs a ha ge)
  have bound : |a 3 - 1/4 - b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(ha.1 3).1,(ha.1 3).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  exact bound.trans (e.trans (le_add_of_nonneg_left he.le))


end
end DiamondDimerizationEntropy.DiamondBackground
