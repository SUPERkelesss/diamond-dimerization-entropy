module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismPacking.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismTiles

/-! Within-tile coordinate changes. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Grid3 OpenRouting Finset
open GridIce (diamond)
noncomputable section

variable {d R T : ℕ} {σ : ℕ → Bool}

theorem across_tile (reg : Regular σ d) (i : Index T R) (x y : Tile d) (j : Fin 3)
    (e : GridIce.dst diamond j.castSucc x.val = y.val) :
    level i y = level i x ∧ pos σ i y = pos σ i x + hop (σ (level i x)) j := by
  rw [reg.level i x]
  unfold pos level
  rw [← e]
  fin_cases j <;> simp [GridIce.dst,diamond,GridIce.off,e1,e2,hop,mul_add,add_assoc]

theorem above_tile (σ : ℕ → Bool) (i : Index T R) (x y : Tile d)
    (e : GridIce.dst diamond 3 x.val = y.val) :
    level i y = level i x + 1 ∧ pos σ i y = pos σ i x := by
  have a := level_eq i x
  have b := level_eq i y
  unfold pos
  rw [← e] at b ⊢
  simp [GridIce.dst,GridIce.off,e3] at b ⊢
  omega

def link := finRotate 4

@[simp] theorem link_h (j : Fin 3) : link j.castSucc = j.succ := by fin_cases j <;> rfl
@[simp] theorem link_v : link 3 = 0 := rfl


end
end DiamondDimerizationEntropy.Prism
