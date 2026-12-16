module

public import DiamondDimerizationEntropy.FastRoll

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

omit [NeZero K] in
theorem dx_unit (h : Secant U) (i k : ℕ) :
    dx N U i k ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := h.horizontal _ (coord_le N k) _ _ (coord_mono N (Nat.le_succ i))
  rw [coord_step] at b
  refine ⟨mul_nonneg (res_pos N).le a, (mul_le_mul_of_nonneg_left b (res_pos N).le).trans_eq ?_⟩
  have := res_pos N
  field_simp

omit [NeZero K] in
theorem diagonal (h : Secant U) (i k : ℕ) :
    dx N U i (k+1) + dz N U (i+1) k ≤ 1 ∧ dx N U i (k+1) - dz N U i k ≤ 1 := by
  have r : (N:ℝ)*(1/N) = 1 := by have := res_pos N; field_simp
  have p : 0 < 1/(N:ℝ) := by have := res_pos N; positivity
  constructor
  · have a := h.cone (ScalarGrid.coord N i) (ScalarGrid.coord N (i+1)) _ _ (coord_le N (k+1)) (coord_le N k)
      (by rw [abs_sub_comm,coord_step,coord_step,abs_of_pos p])
    rw [coord_step] at a
    rw [dx,dz,← mul_add,add_comm,sub_add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left a (res_pos N).le).trans_eq r
  have a := h.cone (ScalarGrid.coord N i) (ScalarGrid.coord N (i+1)) _ _ (coord_le N k) (coord_le N (k+1))
    (by rw [coord_step,coord_step,abs_of_pos p])
  rw [coord_step] at a
  rw [dx,dz,← mul_sub,sub_sub_sub_cancel_right]
  exact (mul_le_mul_of_nonneg_left a (res_pos N).le).trans_eq r

theorem roll_unit (h : Secant U) (i k : ℕ) :
    dx N (roll K N 0 U) i k ∈ Set.Icc (0:ℝ) 1 := by
  rw [roll_dx,add_zero]
  exact ⟨expect_nonneg fun _ _ => (dx_unit h _ _).1,
    expect_le (nonempty_range_iff.mpr (NeZero.ne K)) fun _ _ => (dx_unit h _ _).2⟩

omit [NeZero K] in
theorem roll_jump (a : Lip 2 1 U) (K i k : ℕ) :
    dz N (roll K N 0 U) i k - dz N (roll K N 0 U) (i+1) k ≤ 2/(K:ℝ) := by
  have eq : (∑ j ∈ range K, (dz N U (i+1+j) k - dz N U (i+j) k)) =
      dz N U (i+K) k - dz N U i k := by
    simpa only [show ∀ j : ℕ, i+1+j = i+(j+1) by intros; omega,add_zero]
      using sum_range_sub (fun j => dz N U (i+j) k) K
  rw [roll_dz,roll_dz,← neg_sub,← expect_sub_distrib,expect_eq_sum_div_card,eq,
    card_range,← neg_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (dz_bound (N := N) a i k)).2,
    (abs_le.mp (dz_bound (N := N) a (i+K) k)).1]

theorem roll_diagonal (a : Candidate f U) (i k : ℕ) :
    dx N (roll K N 0 U) i (k+1) + dz N (roll K N 0 U) (i+1) k ≤ 1 ∧
    dx N (roll K N 0 U) i (k+1) - dz N (roll K N 0 U) (i+1) k ≤ 1+2/(K:ℝ) := by
  have s := nonempty_range_iff.mpr (NeZero.ne K)
  constructor
  · rw [roll_dx,add_zero,roll_dz,← expect_add_distrib]
    apply expect_le s
    intro j _
    rw [show i+1+j = i+j+1 by omega]
    exact (diagonal a.cone _ _).1
  have l : dx N (roll K N 0 U) i (k+1) - dz N (roll K N 0 U) i k ≤ 1 := by
    rw [roll_dx,add_zero,roll_dz,← expect_sub_distrib]
    exact expect_le s fun _ _ => (diagonal a.cone _ _).2
  linarith only [l,roll_jump (N := N) a.lip K i k]

structure Margin (K : ℕ) (r B : ℝ) : Prop where
  low : 0 < r
  high : r ≤ 1
  err : 2/(K:ℝ) ≤ r/4
  mean : |B| ≤ r/8

theorem trial_bounds (a : Candidate f U) (m : Margin K r B) (i k : ℕ) :
    0 ≤ dx N (roll K N B (mix r U)) i k ∧
    dx N (roll K N B (mix r U)) i k ≤ 1-r/4 := by
  obtain ⟨l,u⟩ := roll_unit (N := N) (K := K) a.cone i k
  rw [trial_dx]
  constructor
  · linarith only [m.low,abs_le.mp m.mean,mul_nonneg (sub_nonneg.mpr m.high) l]
  linarith only [m.low,abs_le.mp m.mean,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr m.high)]

theorem trial_mem (a : Candidate f U) (m : Margin K r B) (i k : ℕ) :
    stencil N (roll K N B (mix r U)) i k ∈ triangle := by
  refine ⟨(trial_bounds a m i (k+1)).1,?_⟩
  obtain ⟨l,u⟩ := roll_diagonal (K := K) (N := N) a i k
  simp only [stencil,trial_dx,trial_dz]
  have le : (1-r)*(2/K) ≤ r/4 :=
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ m.low.le)).trans m.err
  constructor
  · linarith only [m.low,abs_le.mp m.mean,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr m.high)]
  linarith only [le,m.low,abs_le.mp m.mean,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr m.high)]

end
end DiamondDimerizationEntropy.Fast
