module

public import DiamondDimerizationEntropy.FastMatch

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

variable {D ε : ℝ} {W : P → ℝ}

omit [NeZero N] in
theorem roll_error (h : Lip 2 1 U) (x : ℝ) :
    |roll K N B U (x,0) - U (x,0) - B*x| ≤ 2*ScalarGrid.coord N K := by
  simp only [roll,add_sub_right_comm (𝔼 j ∈ range K, U (x+ScalarGrid.coord N j,0)) (B*x),
    add_sub_cancel_right]
  apply abs_mean_const (nonempty_range_iff.mpr (NeZero.ne K))
  intro j hj
  have l := h.x (x+ScalarGrid.coord N j) x 0
  rw [add_sub_cancel_left,abs_of_nonneg (coord_le N j)] at l
  exact l.trans (mul_le_mul_of_nonneg_left (coord_mono N (mem_range.mp hj).le) (by norm_num))

omit [NeZero N] in
theorem trial_base (a : Candidate f U) (w : PlaneClass.Fixed f W)
    (hr : r ∈ Set.Icc (0:ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |base (roll K N B (mix r U)) x - base W x| ≤ 4*ScalarGrid.coord N K + 2*r + |B| := by
  have p := abs_le.mp (roll_error (B := B) (K := K) (N := N) (mix_lip a.lip hr) x)
  have q := abs_le.mp (roll_error (B := B) (K := K) (N := N) (mix_lip a.lip hr) 0)
  have bx := abs_le.mp (show |B*x| ≤ |B| by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2)
  obtain ⟨s,t⟩ := a.cone.horizontal 0 le_rfl 0 x hx.1
  have mx : |mix r U (x,0)-mix r U (0,0)-(U (x,0)-U (0,0))| ≤ 2*r := by
    unfold mix
    rw [abs_le]
    constructor <;> nlinarith only [hr.1,mul_nonneg hr.1 hx.1,mul_le_mul_of_nonneg_left hx.2 hr.1,
      mul_nonneg hr.1 s,mul_le_mul_of_nonneg_left t hr.1]
  rw [base,base,show (0:P) = (0,0) from rfl,w x,w 0,← a.trace x,← a.trace 0,abs_le]
  constructor <;> linarith only [p,q,bx,abs_le.mp mx]

theorem trial_penalty (a : Candidate f U) (w : PlaneClass.Fixed f W)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ D) :
    (force N W hd).cost ((realize N (roll K N B (mix r U))).b 0) ≤
      D/16*(4*ScalarGrid.coord N K+2*r+|B|)^2 := by
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ D/16 by positivity)
  apply expect_le (nonempty_range_iff.mpr (NeZero.ne N))
  intro i hi
  have l := (mem_range.mp hi).le
  have h := abs_le.mp (trial_base (N := N) (K := K) (B := B) a w hr
    (x := ScalarGrid.coord N i) ⟨coord_le _ _,(coord_mono N l).trans_eq (coord_one N)⟩)
  rw [primitive_bottom (realizes _ _ 0) l,primitive_bottom (realizes _ _ 0) l]
  exact sq_le_sq' h.1 h.2

theorem choose_mix (D : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ D/16*(2*r)^2 < ε := by
  have c : Continuous (fun r : ℝ => D/16*(2*r)^2) := by fun_prop
  have a : ∀ᶠ r : ℝ in 𝓝[>] 0, D/16*(2*r)^2 < ε :=
    (c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using he)))
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧ D/16*(2*t)^2 < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1)),a] with t h l u
    exact ⟨h,l,u⟩
  exact e.exists

theorem choose_shift {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, NeZero K ∧ 2/(K:ℝ) ≤ r/4 := by
  have l : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨k,h,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (l.eventually (ge_mem_nhds (show 0 < r/4 by positivity)))).exists
  exact ⟨k,⟨h.ne'⟩,e⟩

end
end DiamondDimerizationEntropy.Fast
