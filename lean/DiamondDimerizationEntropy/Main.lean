module

public import DiamondDimerizationEntropy.StrictEntropy
public import DiamondDimerizationEntropy.DiamondGraphs

@[expose] public section
namespace DiamondDimerizationEntropy.Diamond
open PhysicalBoxes TorusGeometry ClosedIce Layers BoxRates Filter Topology
noncomputable section

variable {a b h : ℕ}

open ThermodynamicLimit

variable {A B H : ℕ → ℕ}

/-- Joint limits. The three periods may grow at unrelated rates. -/
theorem joint_limits (ha : Tendsto A atTop atTop) (hb : Tendsto B atTop atTop)
    (hh : Tendsto H atTop atTop) :
    Tendsto (fun n => Real.log (D (hexagonal (A n) (B n) (H n))) /
      (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 sIh) ∧
    Tendsto (fun n => Real.log (D (cubic (A n) (B n) (H n))) /
      (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 sIc) := by
  have h2 : Tendsto (fun n => 2*H n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hh
  constructor
  · apply ((valid ih).2 A B H ha hb hh).congr'
    filter_upwards [ha.eventually (eventually_gt_atTop 1),hb.eventually (eventually_gt_atTop 1),
      hh.eventually (eventually_gt_atTop 0)] with n x y z
    exact (graph_rates x y z).1.symm
  apply ((valid ic).2 A B _ ha hb h2).congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 1),hb.eventually (eventually_gt_atTop 1),
    hh.eventually (eventually_gt_atTop 0)] with n x y z
  exact (graph_rates x y z).2.symm

/-- For the two simple graphs with the same N = 4abh atoms, the
hexagonal per-atom perfect-matching entropy is strictly larger.
The count D uses Mathlib's Subgraph.IsPerfectMatching. -/
theorem strict_matching_entropy :
    ∃ s_h s_c : ℝ, s_h > s_c ∧ ∀ A B H : ℕ → ℕ,
      Tendsto A atTop atTop → Tendsto B atTop atTop → Tendsto H atTop atTop →
      Tendsto (fun n => Real.log (D (hexagonal (A n) (B n) (H n))) /
        (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 s_h) ∧
      Tendsto (fun n => Real.log (D (cubic (A n) (B n) (H n))) /
        (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 s_c) :=
  ⟨sIh,sIc,sIc_lt_sIh,fun _ _ _ => joint_limits⟩

theorem positive_log_ratio :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B H : ℕ → ℕ,
      Tendsto A atTop atTop → Tendsto B atTop atTop → Tendsto H atTop atTop →
      Tendsto (fun n =>
        Real.log ((D (hexagonal (A n) (B n) (H n)) : ℝ) / D (cubic (A n) (B n) (H n))) /
        (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 δ) := by
  refine ⟨sIh-sIc,sub_pos.mpr sIc_lt_sIh,?_⟩
  intro A B H ha hb hh
  obtain ⟨p,q⟩ := joint_limits ha hb hh
  apply (p.sub q).congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 1),hb.eventually (eventually_gt_atTop 1),
    hh.eventually (eventually_gt_atTop 0)] with n x y z
  obtain ⟨l,r⟩ := count_pos x y z
  rw [Real.log_div (Nat.cast_ne_zero.mpr l.ne') (Nat.cast_ne_zero.mpr r.ne'),sub_div]

end
end DiamondDimerizationEntropy.Diamond
