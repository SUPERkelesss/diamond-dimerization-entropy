module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ProjectionThree.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod

/-! Loomis–Whitney in dimension three. Two triples in one xy fiber are
recoverable from the xz projection of the first and the yz projection of the second. -/

public section
namespace DiamondDimerizationEntropy.ProjectionThree
open Finset

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem loomis (S : Finset (α × β × γ)) :
    S.card ^ 2 ≤ (S.image (fun p => (p.1,p.2.1))).card *
      (S.image (fun p => (p.1,p.2.2))).card * (S.image (fun p => p.2)).card := by
  let xy := fun p : α × β × γ => (p.1,p.2.1)
  let xz := fun p : α × β × γ => (p.1,p.2.2)
  let A := S.image xy
  let B := S.image xz ×ˢ S.image Prod.snd
  let proj := fun p : (α × γ) × (β × γ) => (p.1.1,p.2.1)
  let F := fun v => S.filter (fun p => xy p = v)
  let G := fun v => B.filter (fun p => proj p = v)
  have bound (v : α × β) : (F v).card ^ 2 ≤ 1 * (G v).card := by
    rw [sq, ← card_product, one_mul]
    apply card_le_card_of_injOn (fun p => (xz p.1,p.2.2))
    · intro p hp
      obtain ⟨h1,h2⟩ := mem_product.mp hp
      obtain ⟨s1,e1⟩ := mem_filter.mp h1
      obtain ⟨s2,e2⟩ := mem_filter.mp h2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ s1,mem_image_of_mem _ s2⟩,?_⟩
      have ex := congrArg Prod.fst e1
      have ey := congrArg Prod.snd e2
      exact Prod.ext ex ey
    · rintro ⟨⟨x,y,z⟩,⟨a,b,c⟩⟩ hp ⟨⟨x',y',z'⟩,⟨a',b',c'⟩⟩ hq e
      simp only [mem_coe,mem_product,F,mem_filter,xy,xz,Prod.mk.injEq] at hp hq e ⊢
      exact ⟨⟨e.1.1,congrArg Prod.snd (hp.1.2.trans hq.1.2.symm),e.1.2⟩,
        congrArg Prod.fst (hp.2.2.trans hq.2.2.symm),e.2⟩
  have total : S.card = ∑ v ∈ A, (F v).card :=
    card_eq_sum_card_fiberwise (f := xy) fun _ hp => mem_image_of_mem xy hp
  have upper : (∑ v ∈ A, (G v).card) ≤ B.card := by
    unfold G
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul A (f := fun _ => (1:ℕ))
    (g := fun v => (G v).card) (r := fun v => (F v).card)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun v _ => bound v)
  rw [← total, ← card_eq_sum_ones] at cs
  have le := cs.trans (Nat.mul_le_mul_left _ upper)
  unfold B at le
  rw [card_product, ← mul_assoc] at le
  exact le

end DiamondDimerizationEntropy.ProjectionThree
