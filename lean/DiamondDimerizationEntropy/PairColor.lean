module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairColor.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Order

public section
namespace DiamondDimerizationEntropy.PairGraph
open Function

private theorem free_color {α : Type} (a b : α → α)
    (ha : Involutive a) (hb : Involutive b) (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) :
    ∃ f : α → Bool, (∀ x, f (a x) ≠ f x) ∧ ∀ x, f (b x) ≠ f x := by
  classical
  let T := a ∘ b
  have inj : Injective T := ha.injective.comp hb.injective
  have no (n : ℕ) (x : α) : T^[n] x ≠ a x := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      match n with
      | 0 => exact (fa x).symm
      | 1 => exact fun eq => fb x (ha.injective eq)
      | n+2 =>
        intro eq
        rw [iterate_succ_apply',iterate_succ_apply] at eq
        apply ih n (by omega) (T x)
        apply inj
        rw [eq]
        simp [T,ha (b x),hb x]
  let orbit := fun x => {y : α | (∃ n : ℕ, T^[n] x = y) ∨ (∃ n : ℕ, T^[n] y = x)}
  have next (x : α) : orbit (T x) = orbit x := by
    ext y
    constructor
    · rintro (⟨n,hn⟩ | ⟨n,hn⟩)
      · exact .inl ⟨n+1,hn⟩
      · cases n with
        | zero => exact .inl ⟨1,hn.symm⟩
        | succ n =>
          rw [iterate_succ_apply'] at hn
          exact .inr ⟨n,inj hn⟩
    · rintro (⟨n,hn⟩ | ⟨n,hn⟩)
      · cases n with
        | zero => exact .inr ⟨1,congrArg T hn.symm⟩
        | succ n => exact .inl ⟨n,hn⟩
      · exact .inr ⟨n+1,by rw [iterate_succ_apply',hn]⟩
  have distinct (x : α) : orbit x ≠ orbit (a x) := by
    intro e
    have hx : a x ∈ orbit x := e.symm ▸ (show a x ∈ orbit (a x) from .inl ⟨0,rfl⟩)
    rcases hx with ⟨n,h⟩ | ⟨n,h⟩
    · exact no n x h
    · exact no n (a x) (h.trans (ha x).symm)
  let rank := fun x => embeddingToCardinal (orbit x)
  let f := fun x => decide (rank x < rank (a x))
  have flipA (x : α) : f (a x) ≠ f x := by
    have ne : rank x ≠ rank (a x) := embeddingToCardinal.injective.ne (distinct x)
    rcases ne.lt_or_gt with h | h <;> simp [f,ha x,h,not_lt.mpr h.le]
  refine ⟨f,flipA,fun x => ?_⟩
  have h1 : orbit (b x) = orbit (a x) := by simpa [T,hb x] using (next (b x)).symm
  have h2 : orbit (a (b x)) = orbit x := next x
  have eq : f (b x) = f (a x) := by simp only [f,rank,ha x,h1,h2]
  exact eq.trans_ne (flipA x)

/-- A fixed point is paired with its copy in the other layer. -/
private theorem lift_free {α : Type} (a : α → α) (ha : Involutive a) :
    ∃ A : α × Bool → α × Bool, Involutive A ∧ (∀ x, A x ≠ x) ∧
      ∀ x, a x ≠ x → A (x,false) = (a x,false) := by
  classical
  refine ⟨fun p => (a p.1, if a p.1 = p.1 then !p.2 else p.2),?_,?_,?_⟩
  · rintro ⟨x,i⟩
    by_cases h : a x = x
    · simp [h]
    · simp [ha x,h,Ne.symm h]
  · rintro ⟨x,i⟩
    by_cases h : a x = x <;> simp [h]
  · intro x h
    simp [h]

theorem color {α : Type} (a b : α → α) (ha : Function.Involutive a) (hb : Function.Involutive b) :
    ∃ f : α → Bool, (∀ x, a x ≠ x → f (a x) ≠ f x) ∧ ∀ x, b x ≠ x → f (b x) ≠ f x := by
  obtain ⟨A,hA,fa,ea⟩ := lift_free a ha
  obtain ⟨B,hB,fb,eb⟩ := lift_free b hb
  obtain ⟨f,h,k⟩ := free_color A B hA hB fa fb
  exact ⟨fun x => f (x,false),fun x hx => by simpa only [ea x hx] using h (x,false),
    fun x hx => by simpa only [eb x hx] using k (x,false)⟩

end DiamondDimerizationEntropy.PairGraph
