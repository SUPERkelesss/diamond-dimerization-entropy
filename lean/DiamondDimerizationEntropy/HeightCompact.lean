module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HeightCompact.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

public section
namespace DiamondDimerizationEntropy.HeightCompact
open Set Filter LogGeometry
open scoped NNReal

theorem extract {H : ℕ → P → ℝ} {K : ℝ≥0} {M : ℝ}
    (hl : ∀ n, LipschitzWith K (H n)) (hm : ∀ n, |H n 0| ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ U : P → ℝ, LipschitzWith K U ∧
      TendstoLocallyUniformly (H ∘ σ) U atTop := by
  let R : P → ℝ := fun x => K * dist x 0 + M
  let S : Set C(P, ℝ) := {f | (f : P → ℝ) ∈ Icc (-R) R ∧ LipschitzWith K f}
  have hS : IsCompact S := by
    apply ArzelaAscoli.isCompact_of_equicontinuous
    · have he : ContinuousMap.toFun '' S = Icc (-R) R ∩ {f : P → ℝ | LipschitzWith K f} := by
        ext f
        constructor
        · rintro ⟨g,hg,rfl⟩
          exact hg
        · rintro ⟨hf,hk⟩
          exact ⟨⟨f,hk.continuous⟩,⟨hf,hk⟩,rfl⟩
      rw [he]
      exact isCompact_Icc.inter_right (isClosed_setOfPred_lipschitzWith K)
    · exact (LipschitzWith.uniformEquicontinuous _ K fun f => f.property.2).equicontinuous
  let F : ℕ → C(P, ℝ) := fun n => ⟨H n,(hl n).continuous⟩
  have hf (n : ℕ) : F n ∈ S := by
    have bound (x : P) : |H n x| ≤ R x := by
      have h := (hl n).dist_le_mul x 0
      rw [Real.dist_eq] at h
      have ht := abs_sub_le (H n x) (H n 0) 0
      rw [sub_zero, sub_zero] at ht
      exact ht.trans (add_le_add h (hm n))
    exact ⟨⟨fun x => (abs_le.mp (bound x)).1,fun x => (abs_le.mp (bound x)).2⟩,hl n⟩
  obtain ⟨U,hU,σ,hσ,ht⟩ := hS.tendsto_subseq hf
  refine ⟨σ,hσ,U,hU.2, tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_⟩
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht

end DiamondDimerizationEntropy.HeightCompact
