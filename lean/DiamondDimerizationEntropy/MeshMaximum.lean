module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshMaximum.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshCompact
public import DiamondDimerizationEntropy.MeshBlend

/-! Attainment in finite volume, also in the presence of a
continuous nonlinear penalty on the bottom trace. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {T : ℕ} {σ : ℕ → Bool}
  {U : Flow G}

theorem net_continuous (N : ℕ) (x y : G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :
    ContinuousOn (fun a : Coeffs G => net N (decode a) σ T f) (record x y σ T) := by
  simp only [net,gain,energy,expect_eq_sum_div_card]
  apply ContinuousOn.sub
  · apply Continuous.continuousOn
    simp only [decode]
    fun_prop
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro k hk
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro p _
  apply (continuousOn_const.sub PairGraph.entropy_continuous).comp
    (cont_row σ k p).continuousOn
  exact fun a ha => ha.2.ok k (mem_range.mp hk) p

omit [AddCommGroup G] in
theorem record_net (N : ℕ) (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :
    net N (decode (recordOf U T)) σ T f = net N U σ T f := by
  rw [net,net,gain,gain,record_bottom]
  have e : energy (decode (recordOf U T)) σ T = energy U σ T :=
    sum_congr rfl fun k hk => expect_congr rfl fun _ _ =>
      congrArg charge (record_row (mem_range.mp hk) _)
  rw [e]

def Wins (N : ℕ) (x y : G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ)
    (q : (G → ℝ) → ℝ) (U : Flow G) :=
  Sealed x y 1 σ T U ∧ ∀ V, Sealed x y 1 σ T V →
    net N V σ T f - q (V.b 0) ≤ net N U σ T f - q (U.b 0)

theorem maximize (N : ℕ) (x y : G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ)
    {q : (G → ℝ) → ℝ} (hq : Continuous q) : ∃ U, Wins N x y σ T f q U := by
  have c : Continuous (fun a : Coeffs G => (decode a).b 0) := by
    simp only [decode]
    fun_prop
  obtain ⟨a,ha,b⟩ := (compact_record x y σ T).exists_isMaxOn
    ⟨_,(blank_sealed x y 1 σ T).record⟩
    ((net_continuous N x y σ T f).sub (hq.comp c).continuousOn)
  refine ⟨decode a,ha.2,fun V v => ?_⟩
  simpa only [Set.mem_ofPred_eq,Pi.sub_apply,record_net,record_bottom,Function.comp_apply] using b v.record

end
end DiamondDimerizationEntropy.Mesh
