module

public import DiamondDimerizationEntropy.FastRollPrice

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

open TriangleHeight
variable {N K i k : ℕ} [NeZero N] [NeZero K] {B r : ℝ} {U : P → ℝ} {f : ℝ → ℝ}

def realize (N : ℕ) [NeZero N] (U : P → ℝ) : Flow (ZMod N) where
  b k x := dx N U x.val k - 1/4
  j := (ScalarGrid.sample N U).j
  q k x := 1/4-DimerCost.A (stencil N U x.val k)

omit [NeZero K] in
theorem realized_row (k : ℕ) (x : ZMod N) :
    (realize N U).row up k x =
      DimerCost.row (stencil N U x.val k) (DimerCost.A (stencil N U x.val k)) :=
  by
    rw [DimerCost.row_marks]
    rfl

omit [NeZero K] in
theorem realize_account (h : ∀ i k, stencil N U i k ∈ triangle) (t : ℕ) :
    account (realize N U) t = price N t F U := by
  apply total_eq
  intro i hi k _
  simp only [field,realized_row,ZMod.val_natCast_of_lt hi,DimerCost.F_eq (h i k)]

omit [NeZero K] in
theorem realize_valid (p : Period 1 (1/4+B) U)
    (d : ∀ i, dx N U i 0 ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i k, stencil N U i k ∈ triangle) (t : ℕ) :
    Scalar up t B (realize N U) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro k hk x
    have e := sample_div p N t k hk x
    simp only [realize,ScalarGrid.sample,diff,sub_zero,sub_self,add_zero,one_mul] at e ⊢
    linarith only [e]
  · intro k _ x
    rw [realized_row]
    exact DimerCost.A_row (h _ _)
  · intro x
    change |dx N U x.val 0 - 1/4| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [(d x.val).1,(d x.val).2]
  have e := sample_mass p N 0
  simp only [realize,ScalarGrid.sample,expect_sub_distrib,Fintype.expect_const] at e ⊢
  rw [e]
  ring

theorem realize_trial (a : Candidate f U) (m : Margin K r B) (t : ℕ) :
    let V := realize N (roll K N B (mix r U))
    Scalar up t B V ∧ (∀ k, 0 < k → k ≤ t → Ready (V.b k) (r/4)) ∧
      account V t = price N t F (roll K N B (mix r U)) := by
  have d (i k : ℕ) := trial_bounds (N := N) a m i k
  have h := trial_mem (N := N) a m
  refine ⟨realize_valid (roll_period (mix_period a.period r) _) (fun i =>
    ⟨(d i 0).1,(d i 0).2.trans (sub_le_self _ (by have := m.low; positivity))⟩) h t,
    ?_,realize_account h t⟩
  intro k _ _ x
  simp only [realize]
  constructor <;> linarith only [d x.val k]

end
end DiamondDimerizationEntropy.Fast
