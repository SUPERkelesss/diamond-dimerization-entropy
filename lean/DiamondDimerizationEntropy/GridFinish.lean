module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridFinish.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridLaw
public import DiamondDimerizationEntropy.FlowRound

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3 FlowHall Finset

def Extends (σ : Stack) (D : Finset Cell) (c : ℝ) (F : Wire → ℝ)
    (T : Finset Wire) (G : Wire → ℝ) : Prop :=
  (∀ e ∈ edges σ D, 0 ≤ G e ∧ G e ≤ c) ∧ ∀ e ∈ T, G e = F e

theorem finish (σ : Stack) (D : Finset Cell) {c t : ℝ} {F : Wire → ℝ} {T : Finset Wire}
    (ht : ∃ z : ℤ, t = z) (hc : ∃ z : ℤ, c = z) (law : Law σ D t F)
    (box : ∀ e ∈ edges σ D, 0 ≤ F e ∧ F e ≤ c)
    (sub : T ⊆ edges σ D) (fixed : ∀ e ∈ T, ∃ z : ℤ, F e = z) :
    ∃ G, Law σ D t G ∧ Extends σ D c F T G ∧
      (∀ e ∈ edges σ D, ∃ z : ℤ, G e = z) ∧ (∀ e ∉ edges σ D, G e = F e) := by
  let bound := fun (a : ℝ) (e : Bond σ D) => if e.val ∈ T then F e.val else a
  have bi (a : ℝ) (ha : ∃ z : ℤ, a = z) (e : Bond σ D) : ∃ z : ℤ, bound a e = z := by
    unfold bound
    split
    · exact fixed _ ‹_›
    · exact ha
  have fit : Fits (tail σ D) (head σ D) (budget D t) (bound 0) (bound c)
      (restrictFlow σ D F) := by
    refine ⟨fun e => ?_, fun e => ?_, (law_iff σ D t F).mp law⟩
    · unfold bound
      split
      · exact le_rfl
      · exact (box _ e.property).1
    · unfold bound
      split
      · exact le_rfl
      · exact (box _ e.property).2
  obtain ⟨g,hg,gi⟩ := rounding _ _ _ _ _ (budget_int D ht) (bi 0 ⟨0,by simp⟩) (bi c hc) fit
  let G := fun e => if he : e ∈ edges σ D then g ⟨e,he⟩ else F e
  have eq : restrictFlow σ D G = g := by
    funext e
    simp only [restrictFlow,G,dite_eq_left e.property]
  have lock (e : Bond σ D) (he : e.val ∈ T) : g e = F e.val := by
    apply le_antisymm
    · simpa only [bound,ite_eq_left he] using hg.2.1 e
    · simpa only [bound,ite_eq_left he] using hg.1 e
  refine ⟨G, (law_iff σ D t G).mpr (by rw [eq]; exact hg.2.2), ⟨?_,?_⟩,?_,?_⟩
  · intro e he
    rw [show G e = g ⟨e,he⟩ from congrFun eq ⟨e,he⟩]
    by_cases h : e ∈ T
    · rw [lock ⟨e,he⟩ h]
      exact box e he
    · simpa only [bound,ite_eq_right h] using And.intro (hg.1 ⟨e,he⟩) (hg.2.1 ⟨e,he⟩)
  · intro e he
    exact (congrFun eq ⟨e,sub he⟩).trans (lock _ he)
  · intro e he
    rw [show G e = g ⟨e,he⟩ from congrFun eq ⟨e,he⟩]
    exact gi _
  · intro e he
    simp only [G,dite_eq_right he]

end DiamondDimerizationEntropy.GridIce
