module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsPacking.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridColor
public import DiamondDimerizationEntropy.PairGibbs
public import DiamondDimerizationEntropy.GridErase

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section

def covered (d : ℕ) (T : Finset Cell) := T.biUnion (fun o => cube o d)

def spare (D : Finset Cell) (d : ℕ) (T : Finset Cell) :=
  edges diamond D \ (covered d T ×ˢ (univ : Finset (Fin 4)))

variable {D T : Finset Cell} {d : ℕ} (sub : ∀ o ∈ T, cube o d ⊆ D)
  (dis : ∀ o ∈ T, ∀ p ∈ T, o ≠ p → Disjoint (cube o d) (cube p d))

include sub in
theorem covered_sub : covered d T ⊆ D := by
  intro x hx
  obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hx
  exact sub o ho hx

include dis in
private theorem cubes_disjoint : Set.PairwiseDisjoint (T : Set Cell) (fun o => cube o d) :=
  fun o ho p hp ne => dis o ho p hp ne

include dis in
theorem covered_card : (covered d T).card = T.card*(cube 0 d).card := by
  rw [covered,card_biUnion (cubes_disjoint dis)]
  simp [card_cube]

include sub dis

theorem spare_card :
    (spare D d T).card = (edges diamond D).card - 4*(T.card*(cube 0 d).card) := by
  have inc : covered d T ×ˢ (univ : Finset (Fin 4)) ⊆ edges diamond D :=
    fun e he => (mem_edges diamond D e).mpr (.inl (covered_sub sub (mem_product.mp he).1))
  rw [spare,card_sdiff_of_subset inc,card_product,card_univ,Fintype.card_fin,
    covered_card dis,Nat.mul_comm _ 4]

theorem packing_energy (h : Tilt) (X : Bits) :
    energy D h X ≤ (∑ o ∈ T, energy (cube o d) h X) +
      ((D.card:ℝ) - T.card*((cube 0 d).card:ℝ))*(∑ i, |h i|) := by
  have tail : energy (D \ covered d T) h X ≤
      ((D.card:ℝ) - T.card*((cube 0 d).card:ℝ))*(∑ i, |h i|) := by
    calc
      _ ≤ ∑ _ ∈ D \ covered d T, ∑ i, |h i| := by
        refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
        unfold flow
        cases X (x,i) <;> simp [le_abs_self]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (covered_sub sub),
          Nat.cast_sub (card_le_card (covered_sub sub)),covered_card dis,Nat.cast_mul]
  unfold energy at *
  rw [← sum_sdiff (covered_sub sub),add_comm,covered,sum_biUnion (cubes_disjoint dis)]
  exact add_le_add le_rfl tail

end
end DiamondDimerizationEntropy.PairGraph
