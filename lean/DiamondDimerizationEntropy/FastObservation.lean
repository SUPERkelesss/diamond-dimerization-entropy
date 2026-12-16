module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastObservation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastBundle

/-! Charge the transverse discrepancy only on the measured subslab, retaining the energy lower bound on all remaining layers. -/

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

theorem control_zero : Controls 0 0 := by
  intro a ha
  rw [zero_mul,add_zero]
  exact charge_least ha

omit [NeZero K] in
theorem cell_control (h : Controls ε c) (v : Scalar up (t*l) b V)
    (p : Presents N (t*l) U (actual V)) (e : N = K*l) (a : i < K) (z : k < t)  :
    F (avg K l U i k) + c*(observedQ (avg K l U i k)
      - ScalarGrid.coarse l (fun x y => direction (field V x y)) i k - ε) ≤
    ScalarGrid.coarse l (fun x y => charge (field V x y)) i k := by
  obtain ⟨w,o⟩ := bundle_cost (A := field V) (i := i) (k := k) (l := l)
    (fun _ _ _ hy => v.free.ok _ (shifted_lt z hy) _)
  have l' := h _ w
  rw [slope_bundle p e a z,direction_bundle] at l'
  exact l'.trans o

theorem observation_bound (h : Controls ε c)
    (v : Scalar up (t*l) b V) (p : Presents N (t*l) U (actual V))
    (e : N = K*l) (z : m ≤ t)  :
    action K t (F) (avg K l U) +
      c*(action K m (observedQ) (avg K l U)-raw V (m*l) b-coord K m*ε)
    ≤ account V (t*l) := by
  subst N
  have r := total_mono (K := K) (t := m) (fun _ hi _ hk =>
    cell_control h v p rfl hi (hk.trans_le z))
  rw [total_add,total_mul,total_sub,total_sub,total_const,grouped K m l (fun x y =>
    direction (field V x y)),partial_response v (Nat.mul_le_mul_right l z)] at r
  have g (i) (hi : i < K) (k) (hk : k < t) :=
    cell_control (control_zero) v p rfl hi hk
  simp only [zero_mul,add_zero] at g
  have l' := total_cut z g
  rw [grouped K t l] at l'
  unfold ScalarGrid.action account
  linarith only [r,l']

end
end DiamondDimerizationEntropy.Fast
