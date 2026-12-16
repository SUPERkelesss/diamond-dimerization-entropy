module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BulkRigidity.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ThermodynamicLimit

/-!
A consequence of non-strictness for the two actual three-dimensional
entropy limits. This proof uses only finite counting and matrix estimates
before the last passage to the limit. No hypotheses about infinite Gibbs
states, boundary decay, or gaps of finite matrices are needed.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.BulkRigidity
open PhysicalBoxes ThermodynamicLimit BoxRates TorusGeometry
open Filter Topology TorusRates
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev Side (n : ℕ) := Q (n+1) (n+1)
abbrev SideMap (n : ℕ) := TorusGeometry.positive (n+1) (n+1)

theorem cubic_limit : Tendsto (fun n => cubicRate (SideMap n) n) atTop (𝓝 sIc) := by
  have hn : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact ((valid ic).2 _ _ _ hn hn hn).congr' (Eventually.of_forall fun _ => ic_rate _ _ _)

theorem hex_limit : Tendsto (fun n => hexRate (SideMap n) n) atTop (𝓝 sIh) := by
  have hn : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact ((valid ih).2 _ _ _ hn hn hn).congr' (Eventually.of_forall fun _ => ih_rate _ _ _)

/-- A finite-size form of the norm comparison, in the perfect matching
normalization. The height in the alternating box is twice as large. -/
theorem finite_le {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (d : Layers.Offsets Q) (r : ℕ) :
    cubicRate d r ≤ hexRate d r + Real.log 2 / (2*((r:ℝ)+1)) := by
  have h : (TorusCount.matrix d ^ (r+1)).trace ≤
      (Fintype.card (Layers.Mask Q):ℝ) * Real.exp (upper d r)^(r+1) :=
    (SeamPressure.trace_le (TorusCount.matrix d ^ (r+1))).trans
      (mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le d r) _)) (by positivity))
  have he := Real.log_le_log (total_pos d r) h
  rw [← Real.exp_nat_mul,Real.log_mul (by positivity) (by positivity), Real.log_exp] at he
  have hs := div_le_div_of_nonneg_right he (volume_pos Q r).le
  rw [lower_eq,upper_eq] at hs
  linarith

theorem weak : sIc ≤ sIh := by
  have hc : Tendsto (fun n => cubicRate (SideMap n) n) atTop (𝓝 sIc) := by
    exact cubic_limit
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 2/2)
  rw [mul_zero] at he
  have hh := hex_limit.add he
  rw [add_zero] at hh
  apply le_of_tendsto_of_tendsto hc hh
  filter_upwards with n
  simp only [div_mul_div_comm, mul_one]
  exact finite_le _ _

end
end DiamondDimerizationEntropy.BulkRigidity
