module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalJensen.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalValue

/-! Averaging in the fast coordinate leaves room for the full
cost of the oscillations below the cutoff. This gives the upper
localization bound without fixing any fast oscillation at the top. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {M N T t : ℕ} [NeZero M] [NeZero N] {U : Flow (Rect N M)}
  {σ : ℕ → Bool} {χ : ZMod M → ℝ}

theorem projected_cost (a : U.Admits σ T) (le : ∀ y, χ y ≤ 1)
    {k : ℕ} (hk : k < T) (g : ℝ) :
    (𝔼 p, (vertical N χ) p * atCost U σ g k p) - (𝔼 p, charge (U.row σ k p)) ≤
      (𝔼 y, χ y*atCost (collapse U) σ g k y) - (𝔼 y, charge ((collapse U).row σ k y)) := by
  rw [avg_rect,avg_rect,← expect_sub_distrib,← expect_sub_distrib]
  refine expect_le_expect fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left (collapse_cost a hk y) (sub_nonneg.mpr (le y))
  simp only [atCost,vertical,← mul_expect,expect_sub_distrib]
  rw [show (collapse U).q k y = 𝔼 x, U.q k (x,y) from rfl]
  linarith only [h]

theorem projected_value (a : U.Admits σ T) (le : ∀ y, χ y ≤ 1)
    (ht : t ≤ T) (f : ZMod M → ℝ) (g : ℝ) :
    net N U σ T (vertical N f) + slice N (vertical N χ) U σ t g ≤
      net N (collapse U) σ T f + slice N χ (collapse U) σ t g := by
  have b := sum_le_sum (s := range t) fun k hk =>
    projected_cost a le ((mem_range.mp hk).trans_le ht) g
  have c : (∑ k ∈ Ico t T, 𝔼 p, charge ((collapse U).row σ k p)) ≤
      (∑ k ∈ Ico t T, 𝔼 p, charge (U.row σ k p)) := by
    refine sum_le_sum fun k hk => ?_
    rw [avg_rect]
    exact expect_le_expect fun y _ => collapse_cost a (mem_Ico.mp hk).2 y
  rw [sum_sub_distrib,sum_sub_distrib] at b
  have b' := div_le_div_of_nonneg_right b (res_pos N).le
  rw [sub_div,sub_div] at b'
  rw [net_truncate ht,net_truncate ht N (collapse U) σ f]
  unfold net energy slice
  rw [collapse_gain]
  linarith only [b',div_le_div_of_nonneg_right c (res_pos N).le]

theorem local_upper {V : Flow (ZMod N)} {B α β ε g : ℝ} {f : ZMod M → ℝ}
    (u : U.Admits σ T) (a : Patch σ T t B α β ε (collapse U) V χ) (ff : AffineOn f χ (g/N)) :
    net N U σ T (vertical N f) + slice N (vertical N χ) U σ t g ≤
      optimum N (east N M) (north N M) σ T (vertical N f) +
      (𝔼 y, χ y)*slice N 1 V σ t g + t*(overhead χ ε)/N := by
  refine (projected_value u a.fits.le a.height f g).trans ((a.value ff).trans ?_)
  exact add_le_add_left (add_le_add_left (a.valid.le_optimum N _) _) _

end
end DiamondDimerizationEntropy.Localize
