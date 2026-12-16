module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridBox.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridIndex

/-! Integrating a mesh field over a fixed box is exactly its sum in macroscopic units. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {N t : ℕ} [NeZero N] {s : ℝ}

def box (s : ℝ) : Set P := Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) s
def closed (s : ℝ) : Set P := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) s

theorem box_meas (s : ℝ) : MeasurableSet (box s) := measurableSet_Ico.prod measurableSet_Ico
theorem box_sub (s : ℝ) : box s ⊆ closed s :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

theorem compact_closed (s : ℝ) : IsCompact (closed s) := isCompact_Icc.prod isCompact_Icc
theorem box_finite (s : ℝ) : μ (box s) < ⊤ :=
  (measure_mono (box_sub s)).trans_lt (compact_closed s).measure_lt_top

def block {X : Type} (N : ℕ) (f : ℕ → ℕ → X) (p : P) := f (ix N p.1) (ix N p.2)

theorem block_meas {X : Type} [MeasurableSpace X] (N : ℕ) (f : ℕ → ℕ → X) :
    Measurable (block N f) :=
  (measurable_of_countable (Function.uncurry f)).comp
    (((ix_meas N).comp measurable_fst).prodMk ((ix_meas N).comp measurable_snd))

theorem ix_mem {p : P} (h : p ∈ box (coord N t)) :
    ix N p.1 < N ∧ ix N p.2 < t :=
  ⟨ix_lt (by rw [coord_one]; exact h.1),ix_lt h.2⟩

theorem block_integrable (N : ℕ) [NeZero N] (t : ℕ) (f : ℕ → ℕ → ℝ) :
    IntegrableOn (block N f) (box (coord N t)) μ := by
  let R := (range N) ×ˢ (range t)
  let C := ∑ w ∈ R, |f w.1 w.2|
  have e : IntegrableOn (fun _ => C) (box (coord N t)) μ :=
    integrableOn_const (box_finite _).ne
  refine e.mono' (block_meas N f).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) (box_meas (coord N t))] with p hp
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun w => |f w.1 w.2|) (fun _ _ => abs_nonneg _)
    (show (ix N p.1,ix N p.2) ∈ R from mem_product.mpr
      ⟨mem_range.mpr (ix_mem hp).1,mem_range.mpr (ix_mem hp).2⟩)

def total (N t : ℕ) (f : ℕ → ℕ → ℝ) :=
  (∑ k ∈ range t, 𝔼 i ∈ range N, f i k)/N

theorem box_integral (N : ℕ) [NeZero N] (t : ℕ) (f : ℕ → ℕ → ℝ) :
    (∫ p in box (coord N t), block N f p ∂μ) = total N t f := by
  have e := block_integrable N t f
  rw [IntegrableOn,box,μ,← Measure.prod_restrict] at e
  rw [box,μ,← Measure.prod_restrict,integral_prod_symm _ e]
  have z (y : ℝ) :
      (∫ x in Set.Ico (0:ℝ) 1, block N f (x,y)) = 𝔼 i ∈ range N, f i (ix N y) :=
    ix_mean N (fun i => f i (ix N y))
  simp_rw [z]
  exact (ix_integral N (fun k => 𝔼 i ∈ range N, f i k) t).2

end
end DiamondDimerizationEntropy.ScalarGrid
