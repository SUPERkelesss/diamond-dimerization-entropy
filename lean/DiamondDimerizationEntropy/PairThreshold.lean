module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairThreshold.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairGate
public import DiamondDimerizationEntropy.PairStatsBounds
public import DiamondDimerizationEntropy.PairChoice

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section
variable {a : Tilt} {δ : ℝ} {k j R m L n : ℕ}

def target (D : Finset Cell) (h : Tilt) (i : Fin 4) :=
  expectation diamond D h (totalAt D i) / D.card

def trial (D : Finset Cell) (f : Tilt) (m : ℕ) (a : Tilt) :=
  expectation diamond D f (scatter D m a) / D.card

def midpoint (a b : Tilt) : Tilt := fun i => (a i+b i)/2

theorem threshold (D S : Finset Cell) (p : Ready a δ k m j) (hd : 0 < δ)
    (hj : 1 ≤ j) (hr : depth j ≤ R) (w : 2*R+1 ≤ k*j)
    (hn : 0 < n) (le : 2*L ≤ R) (sub : ∀ o ∈ S, cube o (2*R) ⊆ D)
    {f g h : Tilt} {ε u : ℝ} (nf : ∀ i, |f i-h i| ≤ ε) (ng : ∀ i, |g i-h i| ≤ ε)
    (hu : 0 < u)
    (small : slack R (depth j) L n u ≤ 3*u)
    (trim : (D.card:ℝ)-S.card ≤ u*D.card)
    (err : expense h R m n * ε ≤ u)
    (few : L < 2*n)
    (seen : seenRate D f g (2*n) - seenRate D f g (L+1) ≤ u)
    (drop : powerRate D f g n - powerRate D f g (2*n) ≤ (u/penalty h R u)^2)
    (flat : costCoeff k δ * pairScatter D f g m a ≤ u*D.card) :
    signalSum D f g n ≤ 10*u*D.card := by
  have g1 := gate D S p hd hj hr w hn le sub nf ng hu
  have g2 := late_bound D f g few seen
  have rp := penalty_pos h R hu
  have g3 := mul_le_mul_of_nonneg_left (bad_bound D f g n (div_pos hu rp) drop) rp.le
  rw [show penalty h R u * (2*(u/penalty h R u)*D.card) = 2*u*D.card by field_simp] at g3
  have dn : 0 ≤ (D.card:ℝ) := by positivity
  linarith only [g1,g2,g3,flat,trim,mul_le_mul_of_nonneg_right small dn,
    mul_le_mul_of_nonneg_right err dn,mul_nonneg hu.le dn]

theorem small_noise {D : Finset Cell} (ne : D.Nonempty) {f g a b : Tilt}
    {m : ℕ} {u C : ℝ} (hc : 0 < C)
    (x : trial D f m a ≤ u/(2*C)) (y : trial D g m b ≤ u/(2*C)) :
    C * pairScatter D f g m (midpoint a b) ≤ u*D.card := by
  have dn : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  unfold trial at x y
  have t := (add_le_add ((div_le_iff₀ dn).mp x) ((div_le_iff₀ dn).mp y))
  have q : pairScatter D f g m (midpoint a b) ≤ _ := (mean_noise D f g m a b).trans t
  exact (mul_le_mul_of_nonneg_left q hc.le).trans_eq (by field_simp; ring)

theorem drift_threshold (N n : ℕ) (hn : 0 < n) (f g : Tilt) {u p : ℝ} (hp : 0 ≤ p)
    (small : signalSum (cube 0 N) f g n ≤ 10*u*(cube 0 N).card)
    (edge : ((2+16*n)*p+1)*(excess N/(cube 0 N).card) ≤ u) :
    2*p*(target (cube 0 N) f 3 - target (cube 0 N) g 3) ≤ 11*u + 8*p^2 := by
  have dn : 0 < ((cube 0 N).card:ℝ) := by rw [card_cube]; positivity
  have l := signal_lower N n hn f g hp
  unfold target
  rw [← sub_div,← mul_div_assoc,div_le_iff₀ dn]
  rw [← mul_div_assoc,div_le_iff₀ dn] at edge
  linarith only [l,small,edge]
end

end DiamondDimerizationEntropy.PairGraph
