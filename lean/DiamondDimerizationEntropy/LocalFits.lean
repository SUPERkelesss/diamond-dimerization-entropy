module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalFits.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalMargin

/-! A local test on the cutoff suffices to pay simultaneously for
the difference of the top currents and the divergence correction. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T t : ℕ} {U : Flow (ZMod M)} {V : Flow (ZMod N)} {χ : ZMod M → ℝ}
  {σ : ℕ → Bool} {B δ ε r : ℝ}
variable {α β : ℝ}

structure Fits (χ : ZMod M → ℝ) (U : Flow (ZMod M)) (t : ℕ) (B α β ε : ℝ) : Prop where
  pos : ∀ y, 0 ≤ χ y
  le : ∀ y, χ y ≤ 1
  cost : ∀ y, 2*(χ y*|U.b t y-B| + t*|diff 1 χ y|) ≤ ε*((1-χ y)*α+χ y*β)

theorem q_difference {s : Bool} {b j q b' j' q' : ℝ}
    (a : marks s b j q ∈ domain) (u : marks s b' j' q' ∈ domain) : |q-q'| ≤ 1 := by
  have x := a.1 0
  have y := u.1 0
  cases s <;> simp [marks] at x y <;> rw [abs_le] <;> constructor <;> linarith

theorem correct_bound (u : U.Admits σ T) (v : V.Admits σ t) (ht : t ≤ T)
    (χ : ZMod M → ℝ) (k : ℕ) (p : Rect N M) :
    |correct U V χ t k p| ≤ t*|diff 1 χ p.2| := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => |diff 1 χ p.2|)
    fun i hi => ?_).trans ?_)
  · rw [abs_mul]
    have h := (mem_Ico.mp hi).2
    exact mul_le_of_le_one_right (abs_nonneg _)
      (q_difference (v i h _) (u i (h.trans_le ht) _))
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (abs_nonneg _)

theorem Fits.error (a : Fits χ U t B α β ε) (u : U.Admits σ T) (v : V.Admits σ t)
    (ht : t ≤ T) (k : ℕ) (p : Rect N M) :
    2*|χ p.2*(U.b t p.2-B) + correct U V χ t k p| ≤ ε*((1-χ p.2)*α+χ p.2*β) := by
  refine le_trans ?_ (a.cost p.2)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ (correct_bound u v ht χ k p))
  rw [abs_mul,abs_of_nonneg (a.pos _)]

theorem insert_b {k : ℕ} (hk : k ≤ t) (U : Flow (ZMod M)) (V : Flow (ZMod N))
    (χ : ZMod M → ℝ) (B : ℝ) (p : Rect N M) :
    (insertFlow U V χ t B).b k p =
      ((1-χ p.2)*U.b k p.2 + χ p.2*V.b k p.1) +
        (χ p.2*(U.b t p.2-B) + correct U V χ t k p) := by
  simp only [insertFlow,ite_eq_left hk]
  ring

theorem Fits.base (a : Fits χ U t B α β ε) (u : U.Admits σ T) (v : V.Admits σ t)
    (ht : t ≤ T) (su : Slack U σ T α) (sv : Slack V σ t β) (ha : 0 ≤ α) (hb : 0 ≤ β) (he : ε ≤ 1)
    (p : Rect N M) : |(insertFlow U V χ t B).b 0 p| ≤ 1 := by
  rw [insert_b (Nat.zero_le _)]
  apply (abs_add_le _ _).trans
  have y := mean_slack (su.base p.2) (sv.base p.1) (a.pos p.2) (a.le p.2)
  have l := a.error u v ht 0 p
  have m := add_nonneg (mul_nonneg (sub_nonneg.mpr (a.le p.2)) ha) (mul_nonneg (a.pos p.2) hb)
  linarith only [y,l,mul_le_of_le_one_left m he,m]

end
end DiamondDimerizationEntropy.Localize
