module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneExistence.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneClass
public import DiamondDimerizationEntropy.HeightCompact
import Mathlib.Topology.Order.IsLUB

/-! Exhaustion by bounded measurable sets. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}

theorem of_local_bounds (m : Material a b L) (h : Lip a b U) (ms : MeasurableSet Ω)
    {C : ℝ} (bound : ∀ D ⊆ Ω, MeasurableSet D → μ D < ⊤ → energy L D U ≤ C) :
    FiniteCost L Ω U ∧ energy L Ω U ≤ C := by
  let s (n : ℕ) := Ω ∩ Metric.closedBall (0:P) (n:ℝ)
  have hm (n) : MeasurableSet (s n) := ms.inter measurableSet_closedBall
  have hf (n) : μ (s n) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have mo : Monotone s := fun _ _ he =>
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr he))
  have eq : (⋃ n, s n) = Ω := by
    simp only [s, ← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  have bn (n) := bound (s n) inter_subset_left (hm n) (hf n)
  have hi : IntegrableOn (cost L U) (⋃ n, s n) μ := by
    refine ⟨(measurable_cost m h).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (nonnegative m h))).2 ?_⟩
    rw [setLIntegral_iUnion_of_directed _ mo.directed_le]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (bounded_energy m h (hf n))
      (.of_forall (nonnegative m h))]
    exact ENNReal.ofReal_le_ofReal (bn n)
  have ht := tendsto_setIntegral_of_monotone hm mo hi
  rw [eq] at hi ht
  exact ⟨hi,le_of_tendsto ht (.of_forall bn)⟩

end
end DiamondDimerizationEntropy.PlaneClass
