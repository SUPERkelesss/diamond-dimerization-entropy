module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyFrozenLimit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyFrozen
import DiamondDimerizationEntropy.PairShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Real Filter Topology

theorem solid_le (D : Finset Cell) (h : Tilt) : solidSum D h ≤ lockSum D h := by
  unfold solidSum lockSum
  apply sum_le_sum
  intro X _
  split
  next s => rw [ite_eq_left s.1]
  next => split <;> positivity

theorem solid_pos (m : ℕ) (h : Tilt) : 0 < solidSum (cube 0 m) h := by
  obtain ⟨C,hC⟩ := solid_bound h
  exact pos_of_mul_pos_right ((lock_pos _ h).trans_le (hC m)) (exp_pos _).le

theorem solid_limit (h : Tilt) :
    Tendsto (fun m => log (solidSum (cube 0 m) h) / vol m) atTop (𝓝 (faceScore h)) := by
  obtain ⟨C,hC⟩ := solid_bound h
  have big : Tendsto (fun m : ℕ => 2*(m:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro m
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have small : Tendsto (fun m : ℕ => C/(2*(m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop big
  have lo : Tendsto (fun m => faceScore h + faceScore h * ((vol (m+1)-vol m)/vol m)
      - C/(2*(m:ℝ)+1)) atTop (𝓝 (faceScore h)) := by
    simpa only [mul_zero,add_zero,sub_zero,vol] using
      (((excess_limit.const_mul (faceScore h)).const_add (faceScore h)).sub small)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo (frozen_limit h) ?_ ?_
  · intro m
    have b := log_le_log (lock_pos _ _) (hC m)
    rw [log_mul (exp_pos _).ne' (solid_pos m h).ne',log_exp] at b
    have a := (le_div_iff₀ (vol_pos (m+1))).mp (face_le (m+1) h)
    have eq : C / (2*(m:ℝ)+1) * vol m = C*(2*(m:ℝ)+1)^2 := by
      rw [vol,card_cube]
      push_cast
      field_simp
    rw [le_div_iff₀ (vol_pos m),sub_mul,eq,add_mul,mul_assoc,
      div_mul_cancel₀ _ (vol_pos m).ne']
    linarith only [a,b]
  · intro m
    exact div_le_div_of_nonneg_right (log_le_log (solid_pos m h) (solid_le _ h)) (vol_pos m).le

end DiamondDimerizationEntropy.PairGraph
