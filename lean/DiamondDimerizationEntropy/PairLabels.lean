module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairLabels.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairBoard
import Mathlib.Data.Fintype.BigOperators

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

variable (σ : Stack) (D : Finset Cell) (X Y : Bits)

def labelsEquiv : {d // Labelled σ D X Y d} ≃
    ((v : ↥(nodes D)) → {d // compatible (row σ X v.val) (row σ Y v.val) d}) where
  toFun d v := ⟨d.val v.val,d.property.1 _ v.property⟩
  invFun g := ⟨fun v => if hv : v ∈ nodes D then (g ⟨v,hv⟩).val else 0, by
    constructor
    · intro v hv
      simp only [dite_eq_left hv]
      exact (g ⟨v,hv⟩).property
    · intro v hv
      simp only [dite_eq_right hv]⟩
  left_inv d := by
    apply Subtype.ext
    funext v
    dsimp only
    split
    · rfl
    · exact (d.property.2 _ ‹_›).symm
  right_inv g := by
    funext v
    apply Subtype.ext
    dsimp only
    rw [dite_eq_left v.property]

instance finiteLabels : Finite {d // Labelled σ D X Y d} :=
  Finite.of_injective _ (labelsEquiv σ D X Y).injective

theorem labels_card (hx : Legal σ D X) (hy : Legal σ D Y) :
    Nat.card {d // Labelled σ D X Y d} = 2^(nodes D).card := by
  rw [Nat.card_congr (labelsEquiv σ D X Y), Nat.card_eq_fintype_card, Fintype.card_pi]
  have count (v : ↥(nodes D)) :
      Fintype.card {d // compatible (row σ X v.val) (row σ Y v.val) d} = 2 := by
    rw [Fintype.card_subtype]
    exact two_labels _ _ (hx _ v.property) (hy _ v.property)
  simp [count]

end
end DiamondDimerizationEntropy.PairGraph
