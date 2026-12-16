module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastAligned.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastLimitData

/-! An observation of depth 1/i is an exact union of cells at resolution i(2n+1). -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {U : P → ℝ} {b j y : ℝ}
  {l K i : ℕ} [NeZero K] [NeZero l] {c : ℝ} {A : ℕ → ℕ → Tilt}

theorem aligned [NeZero i] (n : ℕ)
    (h : Controls ε c) (j : 0 < H)
    (v : Scalar up (H*N) b V) (p : Presents N (H*N) U (actual V))
    (e : N = mesh i n*l)  :
    ScalarGrid.action (mesh i n) (H*mesh i n) (F) (avg (mesh i n) l U) +
      c*(ScalarGrid.action (mesh i n) (2*n+1) (observedQ) (avg (mesh i n) l U)
        - 1/(i:ℝ)*ε)
    ≤ account V (H*N) + c*raw V (N/i) b := by
  have eq : H*N = H*mesh i n*l := by rw [e,mul_assoc]
  have m : N/i = (2*n+1)*l := by
    rw [e,mesh,mul_assoc,Nat.mul_div_cancel_left _ (NeZero.pos i)]
  have g : 2*n+1 ≤ H*mesh i n :=
    (Nat.le_mul_of_pos_left _ (NeZero.pos i)).trans (Nat.le_mul_of_pos_left _ j)
  rw [eq] at v p
  have b' := observation_bound h v p e g
  rw [mesh_coord] at b'
  rw [eq,m]
  linarith only [b']

theorem upper_scale {f : ℕ → ℝ} (h : Upper f 0) (p : 0 < c) :
    Upper (fun n => c*f n) 0 := by
  intro ε he
  filter_upwards [h _ (div_pos he p)] with n hn
  rw [zero_add] at hn ⊢
  rw [mul_comm]
  exact (le_div_iff₀ p).mp hn

end
end DiamondDimerizationEntropy.Fast
