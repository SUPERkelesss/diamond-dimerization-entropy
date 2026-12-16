module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalSlice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalScales

/-! Uniform bounds for replacing a cutoff by a binary interval in an integrated cost. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} {U : Flow G} {N T t H : ℕ} [NeZero N] {σ : ℕ → Bool}

def bill (H : ℕ) (g : ℝ) := H*(bulkP 0 + |g|)

theorem bill_nn (H : ℕ) (g : ℝ) : 0 ≤ bill H g :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg bulk_nonneg (abs_nonneg _))

theorem at_bound (u : U.Admits σ T) {k : ℕ} (h : k < T) (g : ℝ) (p) :
    |atCost U σ g k p| ≤ bulkP 0 + |g| := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (charge_bounds (u k h p)).1]
  exact add_le_add (charge_bounds (u k h p)).2 (mul_le_of_le_one_right (abs_nonneg _)
    ((u.bounds h p).2.2.trans (by norm_num)))

variable [Fintype G]

theorem slice_change (u : U.Admits σ T) (h : t ≤ T) (q : t ≤ H*N)
    (w w' : G → ℝ) (g : ℝ) :
    |slice N w U σ t g - slice N w' U σ t g| ≤ bill H g * gap w w' := by
  have b (k : ℕ) (hk : k ∈ range t) :
      |(𝔼 p, w p*atCost U σ g k p) - (𝔼 p, w' p*atCost U σ g k p)| ≤
        (bulkP 0 + |g|)*gap w w' := by
    rw [← expect_sub_distrib,gap,mul_expect]
    refine (abs_expect_le _ _).trans (expect_le_expect fun p _ => ?_)
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (at_bound u ((mem_range.mp hk).trans_le h) g p) (abs_nonneg _)
  rw [slice,slice,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (res_pos N),div_le_iff₀ (res_pos N)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have p := mul_nonneg (add_nonneg bulk_nonneg (abs_nonneg g)) (gap_nonneg w w')
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) p).trans_eq ?_
  rw [Nat.cast_mul,bill]
  ring

theorem slice_bound [Nonempty G] (u : U.Admits σ (H*N)) (g : ℝ) :
    |slice N 1 U σ (H*N) g| ≤ bill H g := by
  simpa [slice,gap] using slice_change u le_rfl le_rfl 1 0 g

theorem mean_gap (w w' : G → ℝ) : |(𝔼 p, w p) - (𝔼 p, w' p)| ≤ gap w w' := by
  rw [← expect_sub_distrib]
  exact abs_expect_le _ _

theorem weight_change {V : Flow (ZMod N)} (v : V.Admits σ (H*N)) (w w' : G → ℝ) (g : ℝ) :
    |(𝔼 y, w y)*slice N 1 V σ (H*N) g - (𝔼 y, w' y)*slice N 1 V σ (H*N) g| ≤
      bill H g * gap w w' := by
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul (slice_bound v g) (mean_gap w w') (abs_nonneg _) (bill_nn H g)

theorem Trial.mean {V : Flow (ZMod N)} {B r : ℝ} (v : Trial σ t B r V) :
    (𝔼 x, V.b 0 x) = B := by
  rw [← v.free.div.mass le_rfl]
  simp [v.top]

end
end DiamondDimerizationEntropy.Localize
