module

public import DiamondDimerizationEntropy.FastCandidate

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
open ScalarGrid (coord)
variable {N K i k : ℕ} [NeZero N] [NeZero K] {B r : ℝ} {U : P → ℝ} {f : ℝ → ℝ}

/-- Horizontal translation average, followed by a correction of the period. -/
def roll (K N : ℕ) (B : ℝ) (U : P → ℝ) (p : P) :=
  (𝔼 j ∈ range K, U (p.1 + ScalarGrid.coord N j,p.2)) + B*p.1

omit [NeZero N] in
theorem roll_period (a : Period 1 (1/4) U) (B : ℝ) :
    Period 1 (1/4+B) (roll K N B U) := by
  intro x z
  have h (j : ℕ) : U (x+1+ScalarGrid.coord N j,z) = U (x+ScalarGrid.coord N j,z)+1/4 := by
    rw [add_right_comm,a]
  simp only [roll,h,expect_add_distrib,expect_const (nonempty_range_iff.mpr (NeZero.ne K))]
  ring

omit [NeZero N] [NeZero K] in
theorem roll_node (i k : ℕ) :
    node N (roll K N B U) i k =
      (𝔼 j ∈ range K, node N U (i+j) k) + B*ScalarGrid.coord N i := by
  simp only [node,roll,ScalarGrid.coord,Nat.cast_add,add_div]

omit [NeZero K] in
theorem roll_dx (i k : ℕ) :
    dx N (roll K N B U) i k = (𝔼 j ∈ range K, dx N U (i+j) k) + B := by
  have e (j : ℕ) : i+1+j = i+j+1 := by omega
  simp only [dx,roll_node,e,add_sub_add_comm,← mul_sub,coord_step,← expect_sub_distrib,
    ← mul_expect,mul_add]
  have := res_pos N
  field_simp

omit [NeZero N] [NeZero K] in
theorem roll_dz (i k : ℕ) :
    dz N (roll K N B U) i k = 𝔼 j ∈ range K, dz N U (i+j) k := by
  simp only [dz,roll_node,add_sub_add_right_eq_sub,← expect_sub_distrib,← mul_expect]

omit [NeZero K] in
theorem mix_dx (i k : ℕ) :
    dx N (mix r U) i k = (1-r)*dx N U i k + r/4 := by
  simp only [dx,node,mix,add_sub_add_comm,← mul_sub,coord_step]
  rw [mul_add,mul_left_comm,show (N:ℝ)*(r/4*(1/N)) = r/4 by
    have := res_pos N; field_simp]

omit [NeZero K] [NeZero N] in
theorem mix_dz (i k : ℕ) :
    dz N (mix r U) i k = (1-r)*dz N U i k := by
  simp only [dz,node,mix,add_sub_add_right_eq_sub,← mul_sub,mul_left_comm (N:ℝ) (1-r)]

theorem trial_dx (i k : ℕ) :
    dx N (roll K N B (mix r U)) i k = (1-r)*dx N (roll K N 0 U) i k + r/4+B := by
  simp only [roll_dx,mix_dx,expect_add_distrib,expect_const (nonempty_range_iff.mpr (NeZero.ne K)),
    ← mul_expect,add_zero]

omit [NeZero K] [NeZero N] in
theorem trial_dz (i k : ℕ) :
    dz N (roll K N B (mix r U)) i k = (1-r)*dz N (roll K N 0 U) i k := by
  simp only [roll_dz,mix_dz,← mul_expect]

theorem roll_rect (a : Lip 2 1 U) (b : |B| ≤ 1) (i k : ℕ) :
    stencil N (roll K N B U) i k ∈ AngularDomination.rect 3 1 := by
  have s := nonempty_range_iff.mpr (NeZero.ne K)
  constructor
  · simp only [stencil,roll_dx]
    have h : |𝔼 j ∈ range K, dx N U (i+j) (k+1)| ≤ 2 := by
      simpa only [sub_zero] using abs_mean_const s
        (f := fun j => dx N U (i+j) (k+1)) (g := 0) (C := 2)
        (fun j _ => by rw [sub_zero]; exact dx_bound a _ _)
    exact (abs_add_le _ _).trans ((add_le_add h b).trans (by norm_num))
  simp only [stencil,roll_dz]
  simpa only [sub_zero] using abs_mean_const s
    (f := fun j => dz N U (i+1+j) k) (g := 0) (C := 1)
    (fun j _ => by rw [sub_zero]; exact dz_bound a _ _)

end
end DiamondDimerizationEntropy.Fast
