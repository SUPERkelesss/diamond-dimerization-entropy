module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairShell.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairDarts
public import DiamondDimerizationEntropy.GridErase
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology

theorem vertical_sub (σ : Stack) (D : Finset Cell) : D ⊆ vertical σ D :=
  subset_union_left

private theorem edge_box (σ : Stack) (n : ℕ) {e : Wire} (h : e ∈ edges σ (cube 0 n)) :
    e.1 ∈ cube 0 (n+1) := by
  rcases (mem_edges σ _ _).mp h with hx|hx
  · exact cube_mono 0 (Nat.le_succ _) hx
  exact cube_step hx (symm_mem_cube (dst_mem σ _ _))

theorem vertical_box (σ : Stack) (n : ℕ) : vertical σ (cube 0 n) ⊆ cube 0 (n+1) :=
  fun x hx => edge_box σ n ((mem_vertical σ _ x).mp hx)

theorem darts_box (σ : Stack) (n : ℕ) :
    ((darts σ (cube 0 n)).card:ℝ) ≤ 8*((cube 0 (n+1)).card:ℝ) := by
  have sub : edges σ (cube 0 n) ⊆ cube 0 (n+1) ×ˢ (univ : Finset (Fin 4)) :=
    fun _ he => mem_product.mpr ⟨edge_box σ n he,mem_univ _⟩
  have le := card_le_card sub
  simp only [darts,card_product,card_univ,Fintype.card_fin,Fintype.card_bool] at le ⊢
  exact_mod_cast (show (edges σ (cube 0 n)).card * 2 ≤ 8*(cube 0 (n+1)).card by omega)

theorem excess_limit : Tendsto (fun n : ℕ =>
    (((cube 0 (n+1)).card:ℝ) - (cube 0 n).card) / (cube 0 n).card) atTop (𝓝 0) := by
  have big : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have small : Tendsto (fun n : ℕ => 2/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop big
  have lim := ((tendsto_const_nhds (x := (1:ℝ)) |>.add small).pow 3).sub
    (tendsto_const_nhds (x := (1:ℝ)))
  norm_num at lim
  refine lim.congr' (.of_forall fun n => ?_)
  simp only [card_cube,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

end DiamondDimerizationEntropy.PairGraph
