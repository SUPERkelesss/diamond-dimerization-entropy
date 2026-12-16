module

public import DiamondDimerizationEntropy.BlockEntropy
public import DiamondDimerizationEntropy.BlockMoves
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open Filter

namespace Partition

variable [Fintype I] (B : Partition m d I) {Ω : Type} [Fintype Ω]

def Quiet (z : ℝ) (G : Wire → ℝ) :=
  ∀ j : Fin 4, ∑ i, |∑ y : Tile d, (G (B.center i+y.val,j) - 1/4)| ≤ z

omit [Fintype I] in
theorem mean_identity (X : Ω → Block m) (p : Ω → ℝ) (i : I) (j : Fin 4) :
    (∑ y : Tile d, (expectation X p (B.center i+y.val,j) - 1/4)) =
    vol d * (blockMean ((∑ a, p a • values (B.one (X a))) i) j - 1/4) := by
  rw [blockMean,mul_sub,mul_div_cancel₀ _ (vol_pos d).ne',sum_sub_distrib,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  refine congrArg (· - vol d * (1/4)) (sum_congr rfl ?_)
  intro y _
  simp only [expectation,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,values,marks,
    restrictFlow,flow]
  apply sum_congr rfl
  intro a _
  rw [B.one_bit _ _ _ (fromCell diamond (cube 0 d) y j).property]
  rfl

variable [DecidableEq I] [Nonempty Ω]

theorem quiet_mean {δ τ : ℝ} (_t : 0 < τ) (p : 0 < δ)
    (u : ∀ a ∈ domain, ∀ j, δ*|a j - 1/4| ≤ δ*(τ/2) + (bulkP 0 - entropy a))
    (X : Ω → Block m) (inj : Function.Injective X)
    (size : GoodSize d (δ*τ/4)) (lo : vol m * (bulkP 0 - δ*τ/4) ≤ log (Fintype.card Ω)) :
    ∃ w : Ω → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
      B.Quiet (τ*vol m) (expectation X w) := by
  obtain ⟨w,nn,one,hf,le⟩ := B.tight X inj size lo
  let F := ∑ a, w a • values (B.one (X a))
  refine ⟨w,nn,one,?_⟩
  intro j
  have eq (i : I) :
      δ*|∑ y : Tile d, (expectation X w (B.center i+y.val,j) - 1/4)| ≤
        vol d * (δ * (τ/2)) + vol d * (bulkP 0 - entropy (blockMean (F i))) := by
    rw [B.mean_identity,abs_mul,abs_of_pos (vol_pos _),mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (u _ (hf i).mean_mem j) (vol_pos _).le
  apply le_of_mul_le_mul_left _ p
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => eq i) ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← B.volume]
  exact (add_le_add_right le _).trans_eq (by ring)

end Partition

def control (d : ℕ) (τ η : ℝ) :=
  ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω] {m : ℕ}
    (B : Partition m d I) (X : Ω → Block m), Function.Injective X →
    vol m * (bulkP 0 - η) ≤ log (Fintype.card Ω) →
    ∃ w : Ω → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
      B.Quiet (τ*vol m) (expectation X w)

theorem control_exists {τ : ℝ} (t : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d in atTop, control d τ η := by
  obtain ⟨δ,p,u⟩ := strict_at_center (half_pos t)
  refine ⟨δ*τ/4,by positivity,?_⟩
  filter_upwards [good_sizes (show 0 < δ*τ/4 by positivity)] with d hd
  intro I Ω _ _ _ _ m B X inj lo
  exact B.quiet_mean t p u X inj hd lo

end
end DiamondDimerizationEntropy.Blocks
