module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastAnchor.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastSeparation
public import DiamondDimerizationEntropy.ScalarGridAlgebra

/-! Compare the excess with the unforced cost on a fixed-height slab. -/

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

def field (V : Flow (ZMod N)) (i k : ℕ) := V.row up k i

def account (V : Flow (ZMod N)) (t : ℕ) :=
  total N t (fun i k => charge (field V i k))

omit [NeZero N] in
theorem field_projection (h : Presents N t U (actual V)) {i : ℕ} (a : i < N) (e : k < t) :
    projection (field V i k) = stencil N U i k :=
  (project_marks _ _ _).trans (h.state_eq a e)

def raw (V : Flow (ZMod N)) (m : ℕ) (B : ℝ) :=
  response V m B + coord N m * (B/3)

theorem partial_response (_v : Scalar up t B V) (_e : m ≤ t) :
    total N m (fun i k => direction (field V i k)) = raw V m B := by
  unfold field
  rw [total_zmod N m (fun k x => direction (V.row up k x)),raw,response]
  simp only [Flow.row,up,direct_marks,observed,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,ScalarGrid.coord]
  ring

def correction (b g : ℝ) :=
  |floorCost true b g| + |g|

theorem account_eq (_v : Scalar up t b V) (g : ℝ) :
    account V t = excess V up t b g +
      (∑ k ∈ range t, (floorCost true b g+g*(𝔼 x, V.q k x)))/N := by
  unfold account field
  rw [total_zmod N t (fun k x => charge (V.row up k x)),
    layers,← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp only [layer,atCost,up,expect_sub_distrib,← mul_expect]
  ring

theorem adjust (v : Scalar up (H*N) b V) (g : ℝ) :
    |account V (H*N)-excess V up (H*N) b g| ≤ H * correction b g := by
  rw [account_eq v,add_sub_cancel_left,abs_div,abs_of_pos (res_pos N),div_le_iff₀ (res_pos N)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => correction b g)
    (fun k hk => ?_)).trans_eq ?_)
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply add_le_add le_rfl
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ =>
      (v.free.ok.bounds (mem_range.mp hk) _).2.2.trans (by norm_num))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  ring

end
end DiamondDimerizationEntropy.Fast
