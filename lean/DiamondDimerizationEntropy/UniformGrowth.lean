module

public import DiamondDimerizationEntropy.Main

/-! A uniform statement about the original finite counts. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Diamond
open Filter Topology

/-- Beyond one common size threshold the ratio of the two counts grows
at least exponentially in the number of atoms. No rate is prescribed. -/
theorem uniform_growth :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ a b h : ℕ, n₀ ≤ a → n₀ ≤ b → n₀ ≤ 2*h →
      Real.exp (ε * (atoms a b h : ℝ)) ≤
        (D (hexagonal a b h) : ℝ) / D (cubic a b h) := by
  obtain ⟨δ,pos,lim⟩ := positive_log_ratio
  refine ⟨δ/2,half_pos pos,?_⟩
  by_contra! neg
  choose A B H ha hb hh small using neg
  have ta : Tendsto A atTop atTop := tendsto_atTop_mono ha tendsto_id
  have tb : Tendsto B atTop atTop := tendsto_atTop_mono hb tendsto_id
  have th : Tendsto H atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2*m)] with n hn
    have := hh n
    omega
  obtain ⟨n,hn,hi⟩ := ((eventually_gt_atTop 2).and
    ((lim _ _ _ ta tb th).eventually_const_lt (half_lt_self pos))).exists
  have x : 1 < A n := by have := ha n; omega
  have y : 1 < B n := by have := hb n; omega
  have z : 0 < H n := by have := hh n; omega
  obtain ⟨l,r⟩ := count_pos x y z
  have hp : (0 : ℝ) < atoms (A n) (B n) (H n) := by unfold atoms; positivity
  apply (small n).not_ge
  exact (Real.le_log_iff_exp_le (by positivity)).mp ((lt_div_iff₀ hp).mp hi).le

end DiamondDimerizationEntropy.Diamond
