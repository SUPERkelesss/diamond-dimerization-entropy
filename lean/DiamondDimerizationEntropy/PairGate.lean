module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairGate.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairTally
public import DiamondDimerizationEntropy.PairExceptional
public import DiamondDimerizationEntropy.PairMarginal

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section
variable {a : Tilt} {δ : ℝ} {k j R m L n : ℕ}

def costCoeff (k : ℕ) (δ : ℝ) := (2*(k:ℝ))^3 / rate k δ

def signalSum (D : Finset Cell) (f g : Tilt) (n : ℕ) :=
  mean D f g (fun z => ∑ x ∈ D, traceFlux D (routes D z) n x)

def pairScatter (D : Finset Cell) (f g : Tilt) (m : ℕ) (a : Tilt) :=
  mean D f g (fun z => ∑ x ∈ D, fluct m a z.val.level x)

theorem scatter_nn (D : Finset Cell) (f g : Tilt) (m : ℕ) (a : Tilt) :
    0 ≤ pairScatter D f g m a := by
  rw [← mean_const D f g 0]
  exact mean_mono D f g fun _ => sum_nonneg fun _ _ => fluct_nn _ _ _ _

theorem gate (D S : Finset Cell) (p : Ready a δ k m j) (hd : 0 < δ)
    (hj : 1 ≤ j) (hr : depth j ≤ R) (w : 2*R+1 ≤ k*j)
    (hn : 0 < n) (le : 2*L ≤ R) (sub : ∀ o ∈ S, cube o (2*R) ⊆ D)
    {f g h : Tilt} {ε u : ℝ} (nf : ∀ i, |f i-h i| ≤ ε) (ng : ∀ i, |g i-h i| ≤ ε)
    (hu : 0 < u) :
    signalSum D f g n ≤ ((D.card:ℝ)-S.card) + slack R (depth j) L n u * D.card +
    2*mean D f g (fun z => ∑ x ∈ D, late D (routes D z) L n x) +
    penalty h R u * mean D f g (fun z => ∑ x ∈ D, PairGraph.defect D (routes D z) n x) +
    costCoeff k δ * pairScatter D f g m a + expense h R m n * ε * D.card := by
  classical
  have v := rate_pos k hd
  have b := tally D S p hr w hn le hu sub nf ng
  have x := expected_flux D S f g a R L n m sub
    (show 0 ≤ slack R (depth j) L n u by unfold slack; positivity)
    (show 0 < rate k δ * (j:ℝ)^3 by have : 0 < j := hj; positivity)
  have c := mul_le_mul_of_nonneg_right (mass_coeff hj w v) (scatter_nn D f g m a)
  unfold signalSum costCoeff pairScatter
  unfold pairScatter at c
  linarith only [x,b,c]

def excess (N : ℕ) := ((cube 0 (N+1)).card:ℝ)-(cube 0 N).card

theorem signal_lower (N n : ℕ) (hn : 0 < n) (f g : Tilt) {p : ℝ} (hp : 0 ≤ p) :
    2*p*(expectation diamond (cube 0 N) f (totalAt (cube 0 N) 3) -
      expectation diamond (cube 0 N) g (totalAt (cube 0 N) 3)) ≤
      signalSum (cube 0 N) f g n + 8*p^2*(cube 0 N).card + ((2+16*n)*p+1)*excess N := by
  let D := cube 0 N
  have b := mean_mono D f g (fun z => current_lower N n hn z.property hp)
  rw [mean_mul,mean_net,mean_add,mean_add,mean_const,mean_const] at b
  exact b
end

end DiamondDimerizationEntropy.PairGraph
