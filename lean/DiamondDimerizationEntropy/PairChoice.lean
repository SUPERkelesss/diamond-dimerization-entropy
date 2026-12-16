module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairChoice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairSeen
public import Mathlib.Topology.Compactness.Compact

public section
namespace DiamondDimerizationEntropy.PairGraph
open Filter Topology Set

variable {α : Type} (U : Ultrafilter α) (F : α → ℕ → ℝ)

private theorem coordinate_limit {a : ℝ} (bound : ∀ i n, 0 ≤ F i n ∧ F i n ≤ a)
    (n : ℕ) : ∃ x ∈ Icc 0 a, Tendsto (fun i => F i n) (U : Filter α) (𝓝 x) := by
  apply isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i => F i n))
  change ∀ᶠ i in (U : Filter α), F i n ∈ Icc 0 a
  exact Filter.Eventually.of_forall (fun i => bound i n)

theorem rare_seen (bound : ∀ i n, 0 ≤ F i n ∧ F i n ≤ 1) (mon : ∀ i, Monotone (F i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L, ∀ n, ∀ᶠ i in (U : Filter α), F i n - F i (L+1) ≤ ε := by
  choose f range lim using coordinate_limit U F bound
  have mono : Monotone f := fun i j h =>
    le_of_tendsto_of_tendsto (lim i) (lim j) (.of_forall fun k => mon k h)
  obtain ⟨L,hL⟩ := small_rise f (fun n => (range n).2) mono (half_pos he)
  refine ⟨L,fun n => ?_⟩
  exact ((lim n).sub (lim (L+1))).eventually
    (ge_mem_nhds ((hL n).trans_lt (half_lt_self he)))

theorem rare_drop (bound : ∀ i n, 0 ≤ F i n ∧ F i n ≤ 16)
    (mon : ∀ i n, F i (2*n) ≤ F i n) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, ∀ᶠ i in (U : Filter α), F i n - F i (2*n) ≤ ε := by
  choose f range lim using coordinate_limit U F bound
  have mono (n : ℕ) : f (2*n) ≤ f n :=
    le_of_tendsto_of_tendsto (lim _) (lim _) (.of_forall fun k => mon k n)
  obtain ⟨n,hn,le⟩ := small_drop f (fun n => (range n).1) mono (half_pos he) N
  refine ⟨n,hn,?_⟩
  exact ((lim n).sub (lim (2*n))).eventually
    (ge_mem_nhds (le.trans_lt (half_lt_self he)))

end DiamondDimerizationEntropy.PairGraph
