module

public import DiamondDimerizationEntropy.MeshBands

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

variable {k : ℕ} {τ : ℝ}
def Available (L H d N : ℕ) (ε C r η : ℝ) :=
  Odd N → width d ∣ N → ∃ m n R T v, Scale L H d N m n R T v ε C r η

theorem dimensions (hd : 0 < d) (gd : GoodSize d ε) (rim : rimFrac d ≤ ε)
    (hc : 0 ≤ C) (he : 0 < η) (hε : 0 < ε) (hr : 0 < r) (hh : 0 < H)
    (wide : H+3 ≤ D) (odd : Odd D) (div : L ∣ D)
    (slope : 16*H ≤ A*r) (side : 4*(A+4:ℕ)*(2*C+H*bulkP 0) ≤ D*η)
    (big : 8 ≤ K) (top : 40*bulkP 0 ≤ K*η) (cost : D*ε*(2+bulkP 0) ≤ η)
    (hk : 1944 ≤ k) (room : 6*D*K ≤ k)
    (control : Blocks.control d (Blocks.tolerance k) τ)
    (cut : GridIce.lossArea k k (Blocks.span d) 1 ≤ GridIce.rate k (1/4)*n)
    (pin : ∀ m ≥ N, Real.log (CubicWindow.loss m) ≤ PairGraph.vol (CubicWindow.large m)*τ ∧
      Real.log (CubicWindow.expense m) ≤ PairGraph.vol m * ε)
    (large : 15 ≤ n) (tile : 2*d ≤ n) (ratio : K*n ≤ N) (ratio' : N ≤ 2*K*n) :
    Available L H d N ε C r η := by
  intro o dvd
  have hS : shell n ≤ 7*n := by unfold shell thickness; omega
  have mK := Nat.mul_le_mul_right n big
  have hN : 0 < N := by omega
  have hW := Nat.mul_le_mul_right N wide
  rw [Nat.add_mul] at hW
  obtain ⟨m,w⟩ := odd.mul o
  have wm : width m = D*N := w.symm
  have pm : N ≤ m := by omega
  have dp : thickness n ≤ m := by unfold shell at hS; omega
  obtain ⟨J,j⟩ := dvd
  have hJ : 0 < J := Nat.pos_of_ne_zero (by intro u; rw [u,mul_zero] at j; omega)
  have z (B : ℕ) : B*J*width d = B*N := by rw [Nat.mul_assoc,Nat.mul_comm J,← j]
  let v := A*N + shell n + 2
  have hb : K*(shell n+2*d) ≤ 8*N :=
    (Nat.mul_le_mul_left K (by omega : shell n + 2*d ≤ 8*n)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 8 ratio)
  have hv : v + 2*d ≤ (A+4)*N := by unfold v; rw [Nat.add_mul]; omega
  have hw : width (CubicWindow.large m) ≤ k*n := by
    change CubicWindow.W _ ≤ _
    rw [CubicWindow.wide,show CubicWindow.W m = D*N from wm]
    calc
      3*(D*N) = 3*D*N := by ring
      _ ≤ 3*D*(2*K*n) := Nat.mul_le_mul_left _ ratio'
      _ = (6*D*K)*n := by ring
      _ ≤ k*n := Nat.mul_le_mul_right _ room
  have p : width m = D*J*width d := wm.trans (z D).symm
  have test := Blocks.prepare p dp hk hw cut control (pin m pm).1
  refine ⟨m,n,D*J,H*J,v,⟨p,hd,gd,Nat.mul_pos hh hJ,?_,?_,?_,test⟩,z H,?_,?_,?_⟩
  · rw [z H,z D]; omega
  · unfold v; omega
  · rw [z H]; exact slope_budget hh hN hr slope le_rfl
  · rw [z D]; exact mul_dvd_mul div (dvd_refl N)
  · rw [z D]; exact expense_budget hε cost wm (pin m pm).2
  rw [z D]
  exact surface_budget hc he hε rim rfl hv hb (by omega) side top cost

end
end DiamondDimerizationEntropy.Mesh
