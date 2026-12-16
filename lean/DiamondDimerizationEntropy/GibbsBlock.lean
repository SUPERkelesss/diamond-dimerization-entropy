module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsBlock.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsEncode
public import DiamondDimerizationEntropy.GibbsProduct
public import DiamondDimerizationEntropy.GibbsHue

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def cost (h : Tilt) := ∑ i, |h i|

def freeLog (D : Finset Cell) (h : Tilt) := Real.log (part diamond D h)

def localLog (d : ℕ) (h : Tilt) (v : Bits → ℝ) :=
  Real.log (∑ Y : Table diamond (cube 0 d), Real.exp (energy (cube 0 d) h Y.val + v Y.val))

theorem block_log {D T : Finset Cell} {d : ℕ} (sub : ∀ o ∈ T, cube o d ⊆ D)
    (dis : ∀ o ∈ T, ∀ p ∈ T, o ≠ p → Disjoint (cube o d) (cube p d))
    (h : Tilt) (v : Bits → ℝ) :
    freeLog D h + (∑ o ∈ T, expectation diamond D h (fun X => v (piece d o X))) ≤
      ((D.card:ℝ) - T.card*((cube 0 d).card:ℝ))*cost h +
      (spare D d T).card * Real.log 2 + T.card * localLog d h v := by
  let F := fun Y : Table diamond (cube 0 d) => Real.exp (energy (cube 0 d) h Y.val + v Y.val)
  let G := fun X : Table diamond D => ∑ o ∈ T, v (piece d o X.val)
  let C := ((D.card:ℝ) - T.card*((cube 0 d).card:ℝ))*cost h
  have bound := product_bound F (fun X : Table diamond D => Real.exp (energy D h X.val + G X))
    (encode sub) (encode_inj sub) (Real.exp_pos C).le (fun _ => (Real.exp_pos _).le)
    (packed_weight sub dis h v)
  have pos : 0 < ∑ Y, F Y := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  unfold expectation
  rw [sum_comm]
  simp only [← mul_sum]
  apply log_compare (fun X : Table diamond D => energy D h X.val) G
  change _ ≤ Real.exp (C + (spare D d T).card * Real.log 2 + T.card * Real.log (∑ Y, F Y))
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log pos]
  simpa only [Fintype.card_coe] using bound

end
end DiamondDimerizationEntropy.PairGraph
