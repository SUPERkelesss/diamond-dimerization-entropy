module

public import DiamondDimerizationEntropy.MeshScaled

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset Filter Topology OpenRouting SurfaceBlocks
open PairGraph (domain bulkP)
open Blocks (axis shell sideLoss wallLoss bulkLoss)
open scoped BigOperators
noncomputable section

variable {L H N n d l m R T v D K A W : ℕ} {ε C r η : ℝ}
open ThermodynamicLimit

open Blocks (thickness)

/-- Three errors after taking the shallow height H N in a cube of
width D N. The wall thickness is of order N/K. -/
theorem surface_budget (hc : 0 ≤ C) (_he : 0 < η) (_hε : 0 < ε)
    (rim : rimFrac d ≤ ε) (w : W = D*N)
    (side : v+2*d ≤ A*N) (edge : K*(shell n+2*d) ≤ 8*N)
    (hK : 0 < K) (hs : 4*A*(2*C+H*bulkP 0) ≤ D*η)
    (hk : 40*bulkP 0 ≤ K*η) (hd : D*ε*(2+bulkP 0) ≤ η) :
    surfaceLoss W H N d n v ε C ≤ area W*(N*(3*η)) := by
  have bm := bulk_nonneg
  have x : (W:ℝ) = D*(N:ℝ) := by exact_mod_cast w
  have f : ((v+2*d:ℕ):ℝ) ≤ A*(N:ℝ) := by exact_mod_cast side
  have g : K*((shell n+2*d:ℕ):ℝ) ≤ 8*N := by exact_mod_cast edge
  have a : bulkLoss W d ε + W*(W:ℝ)*W*(ε*bulkP 0) ≤ area W*(N*η) := by
    have h : (W:ℝ)*ε*(2+bulkP 0) ≤ N*η := by
      rw [x]; linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) N)]
    unfold bulkLoss volume area
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (W:ℝ)),
      mul_le_mul_of_nonneg_left rim (by positivity : (0:ℝ) ≤ W*(W:ℝ)*W)]
  have b : sideLoss W (H*N) (v+2*d) (N*C) ≤ area W*(N*η) := by
    have h : 4*((v+2*d:ℕ):ℝ)*(2*C+H*bulkP 0) ≤ W*η := by
      rw [x]
      linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) N),
        mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 2*C+H*bulkP 0)]
    rw [area,sideLoss,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ W*(N:ℝ))]
  have c : 5*((shell n+2*d:ℕ):ℝ)*W*W*bulkP 0 ≤ area W*(N*η) := by
    have h : 5*((shell n+2*d:ℕ):ℝ)*bulkP 0 ≤ N*η := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hK)
      linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) N),
        mul_le_mul_of_nonneg_right g bm]
    rw [area]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (W:ℝ))]
  unfold surfaceLoss wallLoss
  linarith only [a,b,c]

theorem expense_budget (he : 0 < ε) (hd : D*ε*(2+bulkP 0) ≤ η) (w : width m = D*N)
    (a : Real.log (CubicWindow.expense m) ≤ PairGraph.vol m * ε) :
    Real.log (CubicWindow.expense m) ≤ area (D*N)*(N*η) := by
  have b : D*ε ≤ η := by
    linarith only [hd,mul_nonneg (by positivity : 0 ≤ D*ε) bulk_nonneg,(by positivity : 0 ≤ D*ε)]
  have u : PairGraph.vol m = ((D*N:ℕ):ℝ)^3 := (Blocks.volume_eq m).trans (by rw [← w])
  refine a.trans ?_
  rw [u,area,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ (D:ℝ)^2*(N:ℝ)^3)]

theorem slope_budget (hh : 0 < H) (hn : 0 < N) (hr : 0 < r) (ha : 16*H ≤ A*r)
    (h : A*N + shell n + 2 ≤ v) :
    ∃ z : ℝ, 0 < z ∧ 2*(H*N:ℕ)*z ≤ r/8 ∧ ((v:ℝ)-shell n-2)*z ≥ 1 := by
  have size : A*(N:ℝ) + shell n + 2 ≤ (v:ℝ) := by exact_mod_cast h
  have e : 16*H*(N:ℝ) ≤ ((v:ℝ)-shell n-2)*r := by
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_right size hr.le]
  have f : 0 < (v:ℝ)-shell n-2 :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) e) hr.le
  refine ⟨_,inv_pos.mpr f,?_,?_⟩
  · rw [Nat.cast_mul,← div_eq_mul_inv,div_le_iff₀ f]
    linarith only [e]
  rw [mul_inv_cancel₀ f.ne']

end
end DiamondDimerizationEntropy.Mesh
