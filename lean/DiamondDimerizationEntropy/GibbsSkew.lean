module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsSkew.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRegion
public import DiamondDimerizationEntropy.GibbsSwap
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
variable {p : Equiv.Perm (Fin 4)} (r : Rotation p)

def region (n : ℕ) := (cube 0 n).image r.A.symm

theorem region_mem (n : ℕ) (x : Cell) : x ∈ region r n ↔ r.A x ∈ cube 0 n := by
  rw [region,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun h => ⟨_,h,r.A.symm_apply_apply x⟩

theorem region_card (n : ℕ) : ((region r n).card : ℝ) = vol n := by
  rw [region,card_image_of_injective _ r.A.symm.injective,vol]

private theorem region_grow (n d : ℕ) (x : Cell) (hx : x ∈ region r n) :
    cube x d ⊆ region r (n+3*d) := by
  intro y hy
  have hd : y-x ∈ cube 0 d := by
    simpa only [mem_cube,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero] using hy
  have eq : r.A (y-x) = r.A y - r.A x := by
    rw [eq_sub_iff_add_eq,← r.linear,sub_add_cancel]
  have he := r.small d _ hd
  rw [eq] at he
  apply (region_mem r _ _).mpr
  apply cube_ball ((region_mem r _ _).mp hx)
  simpa only [mem_cube,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero] using he

theorem skew_bound (n d : ℕ) (h : Tilt) (le : 3*d ≤ n) :
    freeLog (region r n) h ≤ vol (n-3*d) * pressure d h +
      (vol n-vol (n-3*d))*weightLoss h + 4*(vol (n+3)-vol n)*Real.log 2 := by
  have inner : ∀ o ∈ region r (n-3*d), cube o d ⊆ region r n := by
    intro o ho
    simpa only [Nat.sub_add_cancel le] using region_grow r _ d o ho
  have outer : region r n ⊆ region r (n+3) := by
    intro x hx
    exact (region_mem r _ _).mpr (cube_mono 0 (by omega : n ≤ n+3) ((region_mem r _ _).mp hx))
  have edge := region_edges _ _ outer (region_grow r n 1)
  have bound := region_bound _ _ d inner h
  simp only [region_card] at edge bound
  refine bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (Real.log_nonneg (by norm_num))))
  linarith only [edge]

end DiamondDimerizationEntropy.PairGraph
