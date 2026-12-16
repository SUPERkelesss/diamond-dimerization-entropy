module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairExceptional.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridExceptional
public import DiamondDimerizationEntropy.PairObstacle
public import DiamondDimerizationEntropy.PairAverage

public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce

open scoped Classical in
theorem expected_flux (D S : Finset Cell) (f g a : Tilt) (R L n m : ℕ) {t c : ℝ}
    (sub : ∀ o ∈ S, cube o (2*R) ⊆ D) (ht : 0 ≤ t) (hc : 0 < c) :
    mean D f g (fun z => ∑ x ∈ D, traceFlux D (routes D z) n x) ≤
      ((D.card:ℝ)-S.card) + t*D.card +
      2*mean D f g (fun z => ∑ x ∈ D, late D (routes D z) L n x) +
      mean D f g (fun z => ∑ x ∈ D, PairGraph.defect D (routes D z) n x) +
      ((4*(R:ℝ)+1)^3/c)*mean D f g (fun z => ∑ x ∈ D, fluct m a z.val.level x) +
      ∑ i ∈ S, LocalEdit.freq (pairLaw diamond D f g) (trigger D m a R L n c t i) := by
  have point (z : Chain D) :=
    exceptional sub (traceFlux D (routes D z) n) (late D (routes D z) L n)
      (PairGraph.defect D (routes D z) n) (fluct m a z.val.level)
      (fun o => trigger D m a R L n c t o z) ht hc
      (fun x _ => ⟨(abs_le.mp (flux_bound diamond D (routes D z) n (x,3))).2,
        late_nonneg D (routes D z) L n x, abs_nonneg _,noise_nn _ _ x⟩)
      (fun _ _ mass_le no => le_of_not_gt (fun sig => no ⟨mass_le,sig⟩))
  have bound := mean_mono D f g point
  unfold countOn at bound
  rw [mean_add,mean_mark D f g S (trigger D m a R L n c t)] at bound
  simpa only [mean_add,mean_mul,mean_const] using bound

end DiamondDimerizationEntropy.PairGraph
