module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSlice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSubtract

/-! Smoothing on a fixed small fraction of the short period turns
the slice estimate into a pointwise estimate. Its depth bound is
independent of the later choice of the dilation parameter. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {L N k : ℕ} [NeZero L] [NeZero N] {C η u : ℝ}

theorem cap_blur (hk : 0 < k) (hn : k ≤ N) {f : Space L N → ℝ}
    (h : (𝔼 p, |f p|) ≤ u / cap L k) (p) : |blur (kernel N (L*N) (N/k)) f p| ≤ u := by
  have a := (radius hk hn).1
  have b : 0 < cap L k := by have := NeZero.pos L; unfold cap; positivity
  refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun z => cap L k * |f z|)
    fun z _ => ?_).trans ?_)
  · obtain ⟨l,r⟩ := kernel_bound a N (L*N) (p-z)
    rw [abs_mul,abs_of_nonneg l]
    exact mul_le_mul_of_nonneg_right (r.trans (height_le L hk hn)) (abs_nonneg _)
  rw [← mul_expect,mul_comm (cap L k)]
  exact (le_div_iff₀ b).mp h

theorem regular_slice (L : ℕ) [NeZero L] (hc : 0 ≤ C) (he : 0 < η) (hu : 0 < u) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧ ∀ {N T : ℕ} [NeZero N] {σ : ℕ → Bool}
        {U : Flow (Space L N)} {g : Space L N → ℝ}, k ≤ N → K*N ≤ T →
        Test L N C g → Free (X L N) (Y L N) 1 σ T U → energy U σ T ≤ N*C →
        ∃ t ≤ K*N, ∃ V, Free (X L N) (Y L N) 1 σ T V ∧ energy V σ T ≤ N*C ∧
          (∀ p, |V.b t p| ≤ u) ∧ U.value σ T g ≤ V.value σ t g + N*η := by
  obtain ⟨k,hk,e⟩ := choose_radius hc he
  have b : 0 < cap L k := by have := NeZero.pos L; unfold cap; positivity
  obtain ⟨K,hK,f⟩ := find_slice hc (div_pos hu b)
  refine ⟨K,k,hK,hk,?_⟩
  intro N T inst σ U g hn ht hg a bound
  obtain ⟨t,lt,v⟩ := f ht a.ok bound
  obtain ⟨pos,le,_,_⟩ := radius hk hn
  have l := le.trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
  have ker := has_kernel pos le l
  have cut := a.cut (lt.trans ht)
  refine ⟨t,lt,_,ker.free a,(ker.energy_le a.ok).trans bound,cap_blur hk hn v,?_⟩
  have loss := ker.value_le cut (kernel_approx pos le l hg.2)
  have nonneg : 0 ≤ (↑(N/k):ℝ)*C := by positivity
  rw [value_eq,value_eq] at loss ⊢
  linarith only [loss,a.ok.energy_mono (lt.trans ht),e N hn,nonneg,hc]

end
end DiamondDimerizationEntropy.Mesh
