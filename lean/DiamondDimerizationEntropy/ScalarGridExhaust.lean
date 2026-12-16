module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridExhaust.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridIntegral
public import DiamondDimerizationEntropy.PlaneExistence

/-! Exhaust the half-infinite cell by integer heights. Bottom and top edges have zero area. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {a b C : ℝ} {U L : P → ℝ}

theorem box_mono : Monotone box :=
  fun _ _ h => Set.prod_mono (fun _ i => i) (Set.Ico_subset_Ico_right h)

theorem box_le (m : Material a b L) (u : Lip a b U) (h : FiniteCost L (cell 1) U)
    (s : ℝ) : energy L (box s) U ≤ energy L (cell 1) U := by
  let D := Set.Ico (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) s
  have e : μ.restrict (box s) = μ.restrict D := by
    unfold box D μ
    rw [← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := s))]
  have l : D ⊆ cell 1 := Set.prod_mono (fun _ i => i) Set.Ioc_subset_Ioi_self
  have z := setIntegral_mono_set h (.of_forall (nonnegative m u)) (.of_forall l)
  unfold PlaneClass.energy
  rw [e]
  exact z

theorem exhaust (m : Material a b L) (u : Lip a b U)
    (h : ∀ᶠ n : ℕ in atTop, energy L (box n) U ≤ C) :
    FiniteCost L (cell 1) U ∧ energy L (cell 1) U ≤ C := by
  apply of_local_bounds m u (cell_measurable 1)
  intro D sub md fd
  let A := fun n : ℕ => D ∩ box n
  have mo : Monotone A := fun _ _ e => Set.inter_subset_inter_right _ (box_mono (Nat.cast_le.mpr e))
  have eq : (⋃ n, A n) = D := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n => Set.inter_subset_left) ?_
    intro p hp
    obtain ⟨n,hn⟩ := exists_nat_gt p.2
    exact Set.mem_iUnion.mpr ⟨n,hp,(sub hp).1,(sub hp).2.le,hn⟩
  have f : IntegrableOn (PlaneClass.cost L U) (⋃ n, A n) μ := by
    rw [eq]
    exact bounded_energy m u fd
  have lim := tendsto_setIntegral_of_monotone (s := A) (fun n => md.inter (box_meas n)) mo f
  rw [eq] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [h] with n hn
  exact (setIntegral_mono_set (bounded_energy m u (box_finite n)) (.of_forall (nonnegative m u))
    (.of_forall (show A n ⊆ box n from Set.inter_subset_right))).trans hn

end
end DiamondDimerizationEntropy.ScalarGrid
