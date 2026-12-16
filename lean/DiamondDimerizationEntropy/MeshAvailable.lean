module

public import DiamondDimerizationEntropy.MeshDimensions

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

theorem wide_period [NeZero L] (odd : Odd L) (H : ℕ) (B : ℝ) :
    ∃ D : ℕ, H+3 ≤ D ∧ Odd D ∧ L ∣ D ∧ B ≤ D := by
  obtain ⟨w,hw⟩ := exists_nat_gt B
  let z := w+H+3
  have a := Nat.le_mul_of_pos_left (2*z+1) (NeZero.pos L)
  refine ⟨L*(2*z+1),by unfold z at *; omega,odd.mul ⟨z,rfl⟩,dvd_mul_right _ _,?_⟩
  exact hw.le.trans (Nat.cast_le.mpr (by unfold z at *; omega))

theorem available [NeZero L] (odd : Odd L) (hc : 0 ≤ C) (hh : 0 < H)
    (hr : 0 < r) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ᶠ d in atTop, ∀ᶠ N in atTop, Available L H d N ε C r η := by
  obtain ⟨A,slope⟩ := exists_nat_gt (16*(H:ℝ)/r)
  obtain ⟨D,wide,od,div,side⟩ :=
    wide_period odd H (4*(A+4:ℕ)*(2*C+H*bulkP 0)/η)
  obtain ⟨J,top⟩ := exists_nat_gt (40*bulkP 0/η)
  let K := J+8
  have big : 8 ≤ K := by unfold K; omega
  have hk : 0 < K := by omega
  have cap : 40*bulkP 0 ≤ K*η := (div_le_iff₀ he).mp
    (top.le.trans (Nat.cast_le.mpr (by unfold K; omega)))
  obtain ⟨ε,hε,hε',cost⟩ := small_factor (D*(2+bulkP 0)) he
  let k := 6*D*K+1944
  have k0 : 1944 ≤ k := by unfold k; omega
  obtain ⟨τ,p,test⟩ := Blocks.control_exists (Blocks.tol_pos k0)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Blocks.cap_small p).and (Blocks.cap_small hε))
  refine ⟨ε,hε,hε',?_⟩
  filter_upwards [test,sizes hε] with d t size
  obtain ⟨hd,gd,rim⟩ := size
  have z : 0 < GridIce.rate k (1/4) := GridIce.rate_pos k (by norm_num)
  obtain ⟨u,hu⟩ := exists_nat_gt (GridIce.lossArea k k (Blocks.span d) 1 /
    GridIce.rate k (1/4))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop K,
    eventually_ge_atTop ((u+15+2*d)*K)] with N hn hn' len
  let n := N/K
  have b : u+15+2*d ≤ n := (Nat.le_div_iff_mul_le hk).mpr len
  have cut : GridIce.lossArea k k (Blocks.span d) 1 ≤ GridIce.rate k (1/4)*n := by
    rw [mul_comm]
    exact (div_le_iff₀ z).mp (hu.le.trans (Nat.cast_le.mpr (by omega)))
  have ratio : N ≤ 2*K*n := by
    have x := Nat.mod_add_div N K
    have y := Nat.mod_lt N hk
    have z := Nat.le_mul_of_pos_right K (show 0 < n by omega)
    rw [Nat.mul_assoc]
    unfold n at *
    omega
  exact dimensions hd gd rim hc he hε hr hh wide od div (div_lt_iff₀ hr |>.mp slope).le
    ((div_le_iff₀ he).mp side) big cap (by linarith only [cost]) k0 (Nat.le_add_right _ _) t cut
    (fun m hm => ⟨(hM m (hn.trans hm)).1.1,(hM m (hn.trans hm)).2.2⟩)
    (by omega) (by omega) (Nat.mul_div_le N K) ratio

end
end DiamondDimerizationEntropy.Mesh
