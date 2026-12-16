module

public import DiamondDimerizationEntropy.SwitchSplice
public import DiamondDimerizationEntropy.SwitchKernel
@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (bulkP)
open DiamondDimerizationEntropy.Blocks (axis)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {U V : Flow G} {T N t : ℕ} {K f b g : G → ℝ} {σ τ : ℕ → Bool}
  {β r ε δ M C h D η : ℝ}

variable {L k H d : ℕ}

def reversed (t k : ℕ) := if k < t then false else true

theorem reverse_rest (t : ℕ) : rest (reversed t) t = axis true := by
  funext k; simp [reversed,rest,axis]

theorem price_nn (N : ℕ) [NeZero N] (x y : G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :
    0 ≤ optimum N x y σ T f :=
  div_nonneg price_nonneg (res_pos N).le

variable [NeZero L] [NeZero N]

theorem switch_le {f : Space L N → ℝ} (u : Test L N C (field N f))
    (sealTop : CanSeal L H N C η) (hh : 0 < H)
    (ht : t ≤ N) (eq : ∀ i < t, σ i = τ i)
    (hk : 0 < k) (hn : k ≤ N) (rad : (4*(↑(N/k):ℝ)+1)*C ≤ N*η)
    (rr : 0 < r) (rr' : r ≤ 1) (rh : r*(2*C+bulkP 0) ≤ η)
    (he : 0 < η) (hp : 0 < h) (cost : kernelCap L k*(C+η) ≤ h*(r/8)^2)
    (same : SamePrice N (X L N) (Y L N) (rest τ t) (rest σ t) (H*N)
      (kernelCap L k*(4*h)) η) :
    optimum N (X L N) (Y L N) σ (H*N) f ≤
      optimum N (X L N) (Y L N) τ (H*N) f + 5*η := by
  apply optimum_le
  intro U a
  rcases le_total 0 (net N U σ (H*N) f) with pos|neg
  · obtain ⟨z,l,_,_⟩ := radius hk hn
    have m := l.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
    have len := ht.trans (Nat.le_mul_of_pos_left N hh)
    obtain ⟨W,w,e⟩ := switch_value a ht len eq u.basic.1 pos (has_kernel z l m)
      (u.approx hk hn rad) (kernel_sup L hk hn) (kernel_size L hk hn) (cap_one _ _)
      rr rr' hp cost same
    linarith only [e,rh,u.close sealTop w]
  exact neg.trans (add_nonneg (price_nn _ _ _ _ _ _) (by positivity))

theorem switched_test {f : Space L N → ℝ} (u : Test L N C (field N f))
    (sealTop : CanSeal L H N C η) (hh : 0 < H) (ht : t ≤ N)
    (hk : 0 < k) (hn : k ≤ N) (rad : (4*(↑(N/k):ℝ)+1)*C ≤ N*η)
    (rr : 0 < r) (rr' : r ≤ 1) (rh : r*(2*C+bulkP 0) ≤ η)
    (he : 0 < η) (hp : 0 < h) (cost : kernelCap L k*(C+η) ≤ h*(r/8)^2)
    (same : SamePrice N (X L N) (Y L N) (axis true) (axis false) (H*N)
      (kernelCap L k*(4*h)) η) :
    |optimum N (X L N) (Y L N) (axis false) (H*N) f -
      optimum N (X L N) (Y L N) (reversed t) (H*N) f| ≤ 5*η := by
  have e (i) (hi : i < t) : axis false i = reversed t i := by simp [axis,reversed,hi]
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨switch_le u sealTop hh ht e hk hn rad rr rr' rh he hp cost
    (by rw [reverse_rest]; exact same),
    switch_le u sealTop hh ht (fun i hi => (e i hi).symm) hk hn rad rr rr' rh he hp cost
      (by rw [reverse_rest]; exact same.symm)⟩

end
end DiamondDimerizationEntropy.Mesh
