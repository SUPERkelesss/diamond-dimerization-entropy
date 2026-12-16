module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastTube.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastLayer
public import DiamondDimerizationEntropy.MeshPrimitive

/-! On a circle a trace with small L¹ distance to its mean can be joined to the constant state in a short interval. The inverse of the difference operator is bounded into L∞. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem orbit (f : ZMod N → ℝ) (x) : orbitAvg N 1 f x = 𝔼 i, f i := by
  simp only [orbitAvg,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  exact Fintype.expect_equiv (Equiv.subLeft x) _ _ fun _ => rfl

theorem tube_l1 (f : ZMod N → ℝ) (x) :
    |tube N 1 f x| ≤ N*(𝔼 i, |f i|) := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (range_mono i.val_lt.le) (fun _ _ _ => abs_nonneg _)).trans_eq ?_)
  have e := orbit (fun i => |f i|) x
  unfold orbitAvg at e
  rw [zavg_val N (fun j => |f (x-j • (1:ZMod N))|),expect_eq_sum_div_card,card_range] at e
  rw [← e,mul_div_cancel₀ _ (res_pos N).ne']

theorem solve {f : ZMod N → ℝ} (h : (𝔼 i, f i) = 0)
    (hm : 0 < m) (small : N*(𝔼 i, |f i|) ≤ m*δ) :
    ∃ j : ZMod N → ℝ, (∀ p, |j p| ≤ δ) ∧ ∀ p, diff 1 j p = f p / m := by
  refine ⟨fun p => tube N 1 f p / m,fun p => ?_,fun p => ?_⟩
  · have pos : 0 < (m:ℝ) := by positivity
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm δ]
    exact (tube_l1 _ _).trans small
  rw [diff,← sub_div]
  change diff _ (tube N 1 f) p / _ = _
  rw [tube_diff,orbit,h,sub_zero]

def link (m : ℕ) (f j : ZMod N → ℝ) (B : ℝ) : Flow (ZMod N) where
  b k x := (1-k/(m:ℝ))*f x + k/(m:ℝ)*B
  j _ := j
  q _ _ := 1/4

end
end DiamondDimerizationEntropy.Fast
