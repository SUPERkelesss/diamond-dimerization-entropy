module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsEncode.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRestrict
public import DiamondDimerizationEntropy.GibbsPacking
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section
variable {D T : Finset Cell} {d : ℕ}

def encode (sub : ∀ o ∈ T, cube o d ⊆ D) (X : Table diamond D) :
    (↥T → Table diamond (cube 0 d)) × (↥(spare D d T) → Bool) :=
  (fun o => ⟨piece d o.val X.val,piece_sample (sub o.val o.property) X.property⟩,
    fun e => X.val e.val)

theorem encode_inj (sub : ∀ o ∈ T, cube o d ⊆ D) : Function.Injective (encode sub) := by
  intro X Y eq
  apply Subtype.ext
  funext e
  by_cases he : e ∈ edges diamond D
  · by_cases hc : e.1 ∈ covered d T
    · obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hc
      have hy : e.1-o ∈ cube 0 d := by
        simpa only [mem_cube,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero]
          using hx
      have same := congrArg Subtype.val (congrFun (congrArg Prod.fst eq) ⟨o,ho⟩)
      change piece d o X.val = piece d o Y.val at same
      have at_e := congrFun same (e.1-o,e.2)
      rw [piece_eq d o X.val hy,piece_eq d o Y.val hy] at at_e
      simpa using at_e
    · have hs : e ∈ spare D d T := mem_sdiff.mpr ⟨he,fun h => hc (mem_product.mp h).1⟩
      exact congrFun (congrArg Prod.snd eq) ⟨e,hs⟩
  · exact (X.property.2 _ he).trans (Y.property.2 _ he).symm

theorem packed_weight (sub : ∀ o ∈ T, cube o d ⊆ D)
    (dis : ∀ o ∈ T, ∀ p ∈ T, o ≠ p → Disjoint (cube o d) (cube p d))
    (h : Tilt) (v : Bits → ℝ) (X : Table diamond D) :
    Real.exp (energy D h X.val + ∑ o ∈ T, v (piece d o X.val)) ≤
      Real.exp (((D.card:ℝ) - T.card*((cube 0 d).card:ℝ))*(∑ i, |h i|)) *
      ∏ o : ↥T, Real.exp (energy (cube 0 d) h ((encode sub X).1 o).val +
        v ((encode sub X).1 o).val) := by
  rw [← Real.exp_sum,← Real.exp_add,Real.exp_le_exp]
  simp only [encode,piece_energy,sum_add_distrib]
  rw [show (univ : Finset ↥T) = T.attach from rfl,
    Finset.sum_attach T (fun o => energy (cube o d) h X.val),
    Finset.sum_attach T (fun o => v (piece d o X.val))]
  linarith only [packing_energy sub dis h X.val]

end
end DiamondDimerizationEntropy.PairGraph
