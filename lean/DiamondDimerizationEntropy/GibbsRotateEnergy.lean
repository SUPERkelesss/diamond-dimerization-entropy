module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsRotateEnergy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRotate
public import DiamondDimerizationEntropy.GibbsCompression
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Filter Topology

theorem rotate_log {p : Equiv.Perm (Fin 4)} (r : Rotation p) (n : ℕ) (h : Tilt) :
    freeLog (cube 0 (n+1)) h ≤ freeLog (region r n) (h ∘ p) +
      (vol (n+1)-vol n)*cost h + (((edges diamond (cube 0 (n+1))).card:ℝ)-4*vol n)*Real.log 2 := by
  refine compress _ (cube 0 n) _ (cube_mono 0 (Nat.le_succ n)) h (h ∘ p)
    (fun X => ⟨_,rotated_sample r n X⟩) ?_ (fun X => rotate_energy r n X.val h)
  intro X Y eq x hx i
  have sub : r.A.symm x ∈ region r n := by
    rwa [region_mem,Equiv.apply_symm_apply]
  have e : rotated r n X.val = rotated r n Y.val := congrArg Subtype.val eq
  simpa only [rotated_eq r sub,Equiv.apply_symm_apply] using congrFun e (r.A.symm x,p.symm i)

theorem vol_shift (k : ℕ) : Tendsto (fun n => vol (n+k)/vol n) atTop (𝓝 1) := by
  have big : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have small : Tendsto (fun n : ℕ => 2*k/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop big
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).add small).pow 3
  norm_num at lim
  refine lim.congr' (.of_forall fun n => ?_)
  simp only [vol,card_cube,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

end DiamondDimerizationEntropy.PairGraph
