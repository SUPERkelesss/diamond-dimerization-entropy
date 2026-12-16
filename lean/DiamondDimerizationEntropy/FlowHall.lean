module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowHall.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

/-- Assign the demand slots injectively to incident edge slots. -/
theorem slots {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (d : V → ℕ) (c : E → ℕ)
    (h : ∀ S : Finset V, ∑ v ∈ S, d v ≤ ∑ e : E, if l e ∈ S ∨ r e ∈ S then c e else 0) :
    ∃ f : (Σ v, Fin (d v)) → (Σ e, Fin (c e)), Function.Injective f ∧
      ∀ x, l (f x).1 = x.1 ∨ r (f x).1 = x.1 := by
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (x : Σ v, Fin (d v)) (y : Σ e, Fin (c e)) => l y.1 = x.1 ∨ r y.1 = x.1)).mp
  intro A
  let S := A.image Sigma.fst
  let T := univ.filter (fun e => l e ∈ S ∨ r e ∈ S)
  calc
    A.card ≤ (S.sigma (fun v => (univ : Finset (Fin (d v))))).card := by
      apply card_le_card
      intro x hx
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    _ = ∑ v ∈ S, d v := by simp [card_sigma]
    _ ≤ ∑ e : E, if l e ∈ S ∨ r e ∈ S then c e else 0 := h S
    _ = (T.sigma (fun e => (univ : Finset (Fin (c e))))).card := by
      simp [T,card_sigma,sum_filter]
    _ ≤ _ := by
      apply card_le_card
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp (mem_sigma.mp hy).1).2 with hl | hr
      · obtain ⟨x,hx,eq⟩ := mem_image.mp hl
        exact ⟨x,hx,Or.inl eq.symm⟩
      · obtain ⟨x,hx,eq⟩ := mem_image.mp hr
        exact ⟨x,hx,Or.inr eq.symm⟩

end DiamondDimerizationEntropy.FlowHall
