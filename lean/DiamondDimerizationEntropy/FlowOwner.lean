module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowOwner.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Sigma

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

theorem owner {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (d : V → ℕ) (c : E → ℕ)
    (f : (Σ v, Fin (d v)) → (Σ e, Fin (c e)))
    (inj : Function.Injective f) (hit : ∀ x, l (f x).1 = x.1 ∨ r (f x).1 = x.1) :
    ∃ x : E → ℕ, (∀ e, x e ≤ c e) ∧ ∀ v : V, d v ≤ ∑ e : E,
      ((if l e = v then x e else 0) + (if r e = v then c e - x e else 0)) := by
  classical
  let o := fun s : (Σ e, Fin (c e)) =>
    if h : ∃ y, f y = s then h.choose.1 else r s.1
  have used (y) : o (f y) = y.1 := by
    have h : ∃ z, f z = f y := ⟨y,rfl⟩
    unfold o
    rw [dite_eq_left h,inj h.choose_spec]
  have ends (s) : l s.1 = o s ∨ r s.1 = o s := by
    by_cases h : ∃ y, f y = s
    · obtain ⟨y,rfl⟩ := h
      rw [used]
      exact hit y
    · exact Or.inr (by unfold o; rw [dite_eq_right h])
  let x := fun e => ∑ i : Fin (c e), if o ⟨e,i⟩ = l e then 1 else (0 : ℕ)
  let y := fun e => ∑ i : Fin (c e), if o ⟨e,i⟩ = l e then 0 else (1 : ℕ)
  have total (e) : x e + y e = c e := by
    unfold x y
    rw [← sum_add_distrib]
    trans ∑ _ : Fin (c e), (1 : ℕ)
    · refine sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    · simp
  refine ⟨x,fun e => (Nat.le_add_right _ _).trans_eq (total e),?_⟩
  intro v
  let g : Fin (d v) → (Σ e, Fin (c e)) := fun i => f ⟨v,i⟩
  have gi : Function.Injective g := by
    intro i j h
    have eq : (⟨v,i⟩ : Σ v, Fin (d v)) = ⟨v,j⟩ := inj h
    simpa using eq
  let w := fun s => if o s = v then 1 else (0 : ℕ)
  calc
    d v = ∑ s ∈ univ.image g, w s := by
      rw [sum_image gi.injOn]
      simp [w,g,used]
    _ ≤ ∑ s, w s := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun e _ => ?_
      have sub : c e - x e = y e := by have := total e; omega
      rw [sub]
      unfold x y
      have dist (p : Prop) [Decidable p] (a : Fin (c e) → ℕ) :
          (if p then ∑ i, a i else 0) = ∑ i, if p then a i else 0 := by
        by_cases hp : p <;> simp [hp]
      rw [dist, dist (r e = v), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have he : l e = o ⟨e,i⟩ ∨ r e = o ⟨e,i⟩ := ends ⟨e,i⟩
      unfold w
      by_cases hl : o ⟨e,i⟩ = l e
      · simp [hl]
      · simp [hl,he.resolve_left (Ne.symm hl)]

end DiamondDimerizationEntropy.FlowHall
