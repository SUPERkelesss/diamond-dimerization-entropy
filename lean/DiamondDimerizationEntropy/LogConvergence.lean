module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogConvergence.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogCoordinates
public import DiamondDimerizationEntropy.CornerScaling

/-! Pointwise monotonicity in either direction gives decreasing absolute error.
One open error sublevel set then works for all subsequent indices. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogConvergence
open Filter Topology LogGeometry LogCoordinates

variable {U : ℕ → P → ℝ} {V : P → ℝ}

theorem error_antitone {u : ℕ → ℝ} {v : ℝ} (ht : Tendsto u atTop (𝓝 v))
    (hm : Antitone u ∨ Monotone u) : Antitone (fun n => dist v (u n)) := by
  intro m n hmn
  simp only [Real.dist_eq]
  rcases hm with ha | ha
  · have hn : v ≤ u n := le_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h => ha h)
    rw [abs_of_nonpos (sub_nonpos.mpr hn), abs_of_nonpos (sub_nonpos.mpr (hn.trans (ha hmn)))]
    exact neg_le_neg (sub_le_sub_left (ha hmn) v)
  · have hn : u n ≤ v := ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ h => ha h)
    rw [abs_of_nonneg (sub_nonneg.mpr hn), abs_of_nonneg (sub_nonneg.mpr ((ha hmn).trans hn))]
    exact sub_le_sub_left (ha hmn) v

theorem locally_uniform (hU : ∀ n, Continuous (U n)) (hV : Continuous V)
    (ht : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (V x)))
    (hm : ∀ x, Antitone (fun n => U n x) ∨ Monotone (fun n => U n x)) :
    TendstoLocallyUniformly U V atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  obtain ⟨m,hmx⟩ := (Metric.tendsto_nhds.mp (ht x) ε hε).exists
  rw [dist_comm] at hmx
  have ho := isOpen_lt (hV.dist (hU m)) (continuous_const (y := ε))
  refine ⟨_,ho.mem_nhds hmx,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fun y hy => (error_antitone (ht y) (hm y) hn).trans_lt hy

theorem log_uniform (hU : ∀ n, Continuous (U n)) (hV : Continuous V)
    (ht : ∀ x ∈ upper, Tendsto (fun n => U n x) atTop (𝓝 (V x)))
    (hm : ∀ x ∈ upper, Antitone (fun n => U n x) ∨ Monotone (fun n => U n x)) :
    TendstoLocallyUniformly (fun n => U n ∘ toPlane) (V ∘ toPlane) atTop :=
  locally_uniform (fun n => (hU n).comp toPlane_smooth.continuous)
    (hV.comp toPlane_smooth.continuous) (fun x => ht _ (toPlane_mem x))
    (fun x => hm _ (toPlane_mem x))

end DiamondDimerizationEntropy.LogConvergence
