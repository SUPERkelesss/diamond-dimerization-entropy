module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairCount.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairLabels
public import DiamondDimerizationEntropy.PairTable
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

variable (σ : Stack) (D : Finset Cell)

abbrev Twins := {z // Good σ D z}

def twinsEquiv : Twins σ D ≃
    (Σ X : Table σ D, Σ Y : Table σ D, {d // Labelled σ D X.val Y.val d}) where
  toFun z := ⟨⟨z.val.x,z.property.first⟩,⟨z.val.y,z.property.second⟩,⟨z.val.d,z.property.labels⟩⟩
  invFun t := ⟨⟨t.1.val,t.2.1.val,t.2.2.val⟩,t.1.property,t.2.1.property,t.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance twinsFintype : Fintype (Twins σ D) :=
  letI : ∀ X Y : Bits, Fintype {d // Labelled σ D X Y d} :=
    fun _ _ => Fintype.ofFinite _
  Fintype.ofEquiv _ (twinsEquiv σ D).symm

theorem sum_twins (g : Bits → Bits → ℝ) :
    (∑ z : Twins σ D, g z.val.x z.val.y) =
      2^(nodes D).card * ∑ X : Table σ D, ∑ Y : Table σ D, g X.val Y.val := by
  let instLabels : ∀ X Y : Bits, Fintype {d // Labelled σ D X Y d} :=
    fun _ _ => Fintype.ofFinite _
  rw [← Equiv.sum_comp (twinsEquiv σ D).symm, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  change (∑ _d : {d // Labelled σ D X.val Y.val d}, g X.val Y.val) = _
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    labels_card σ D X.val Y.val X.property.1 Y.property.1]
  norm_cast

end
end DiamondDimerizationEntropy.PairGraph
