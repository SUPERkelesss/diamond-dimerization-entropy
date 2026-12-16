module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastDepth.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastVertical

/-! A bounded budget gives a low-deviation slice strictly below the free end, with space to return to the background. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem shallow (sg : Stable g) (D : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ K : ℕ, ∀ {N : ℕ} [NeZero N] {V : Flow (ZMod N)} {B : ℝ},
      |B| < 1/4 → Scalar up (K*N) B V → excess V up (K*N) B g ≤ D →
      ∃ i < K*N, spread (V.b (i+1)) B ≤ u := by
  obtain ⟨d,hd,z⟩ := vertical sg (half_pos hu)
  obtain ⟨K,p⟩ := exists_nat_gt (D/(d*(u/2)))
  refine ⟨K,?_⟩
  intro N inst V B hb v b
  by_contra! bad
  have l (i : ℕ) (hi : i ∈ range (K*N)) : d*(u/2) ≤ layer V up i B g := by
    have h := mem_range.mp hi
    have e := (bad i h).trans_le (z hb v i h)
    rw [mul_comm,← le_div_iff₀ hd]
    linarith only [e]
  have e := sum_le_sum l
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul] at e
  rw [layers,div_le_iff₀ (res_pos N)] at b
  rw [div_lt_iff₀ (by positivity)] at p
  linarith only [e,b,mul_lt_mul_of_pos_right p (res_pos N)]

theorem room_to_return (sg : Stable g) (D : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ H in atTop, ∀ {N : ℕ} [NeZero N] {V : Flow (ZMod N)} {B : ℝ},
      |B| < 1/4 → Scalar up (H*N) B V → excess V up (H*N) B g ≤ D →
      ∃ i, 0 < i ∧ i+N ≤ H*N ∧ spread (V.b i) B ≤ u := by
  obtain ⟨K,b⟩ := shallow sg D hu
  filter_upwards [eventually_ge_atTop (K+1)] with H h
  intro N inst V B hb v e
  have a := Nat.mul_le_mul_right N h
  rw [Nat.succ_mul] at a
  have l : K*N ≤ H*N := by omega
  obtain ⟨i,t,p⟩ := b hb (cut v l) ((excess_cut v l g).trans e)
  exact ⟨i+1,by omega,by omega,p⟩

end
end DiamondDimerizationEntropy.Fast
