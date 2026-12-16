module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsSymmetry.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRotateEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Filter Topology

private theorem rotation_bound {p : Equiv.Perm (Fin 4)} (r : Rotation p) (h : Tilt)
    (d n : ℕ) (le : 3*d ≤ n) :
    vol (n+1)/vol n * bulkP h ≤
      vol (n-3*d)/vol n * pressure d (h ∘ p) +
      (1-vol (n-3*d)/vol n)*weightLoss (h ∘ p) +
      (vol (n+3)/vol n-1)*(4*Real.log 2) +
      (vol (n+1)/vol n-1)*cost h +
      (vol (n+2)/vol n-1)*(4*Real.log 2) := by
  have low := (le_div_iff₀ (vol_pos (n+1))).mp (pressure_ge (n+1) h)
  have edge : ((edges diamond (cube 0 (n+1))).card:ℝ) ≤ 4*vol (n+2) :=
    region_edges _ (cube 0 (n+2)) (cube_mono 0 (Nat.le_succ _))
      (fun _ ho _ hx => cube_step ho hx)
  have bound := mul_le_mul_of_nonneg_right edge (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have pos := vol_pos n
  field_simp
  linarith only [low, bound, rotate_log r n h, skew_bound r n d (h ∘ p) le]

theorem rotation_le {p : Equiv.Perm (Fin 4)} (r : Rotation p) (h : Tilt) :
    bulkP h ≤ bulkP (h ∘ p) := by
  apply le_ciInf
  intro d
  have s : Tendsto (fun n => vol (n-3*d)/vol n) atTop (𝓝 1) := small_collar (3*d)
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have t := ((((s.mul_const (pressure d (h ∘ p))).add
    ((one.sub s).mul_const (weightLoss (h ∘ p)))).add
    (((vol_shift 3).sub one).mul_const (4*Real.log 2))).add
    (((vol_shift 1).sub one).mul_const (cost h))).add
    (((vol_shift 2).sub one).mul_const (4*Real.log 2))
  have e := le_of_tendsto_of_tendsto ((vol_shift 1).mul_const (bulkP h)) t
    ((eventually_ge_atTop (3*d)).mono fun n hn => rotation_bound r h d n hn)
  simpa using e

theorem swap_bulkP (i j : Fin 4) (h : Tilt) : bulkP (h ∘ Equiv.swap i j) = bulkP h := by
  obtain ⟨r⟩ := swap_rotation i j
  refine le_antisymm ?_ (rotation_le r h)
  have e : (h ∘ Equiv.swap i j) ∘ Equiv.swap i j = h := by
    funext x
    simp
  simpa only [e] using rotation_le r (h ∘ Equiv.swap i j)

end DiamondDimerizationEntropy.PairGraph
