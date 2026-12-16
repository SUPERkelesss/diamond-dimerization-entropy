module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridPhase.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridChart
public import DiamondDimerizationEntropy.GridShell

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem phase {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (l r : E → V) {w : Cell → Bool → V} {π : V → Cell} {D : Finset Cell} {u v : Cell}
    (h : Chart l r w π D) (hd : box u v ⊆ D)
    (h₁ : u.1 < v.1) (h₂ : u.2.1 < v.2.1) (h₃ : u.2.2 < v.2.2)
    (S : Finset V) (same : ∀ x ∈ shell u v, ∀ i, ∀ e, l e = w x i ∨ r e = w x i →
      (l e ∈ S ↔ r e ∈ S)) :
    ∀ x ∈ shell u v, ∀ i, (w x i ∈ S ↔ w u false ∈ S) := by
  have sub : shell u v ⊆ D := (filter_subset _ _).trans hd
  have transfer {x : Cell} (hx : x ∈ shell u v) {i : Bool} {y : V}
      (e : linked l r (w x i) y) : w x i ∈ S ↔ y ∈ S := by
    obtain ⟨f,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := e
    · simpa only [hl,hr] using same x hx i f (.inl hl)
    · simpa only [hl,hr] using (same x hx i f (.inr hr)).symm
  have local_eq (x : Cell) (hx : x ∈ shell u v) (i : Bool) :
      w x i ∈ S ↔ w x false ∈ S := by
    cases i
    · rfl
    · exact (transfer hx (h.withinCell x (sub hx))).symm
  intro x hx i
  refine (local_eq x hx i).trans (shell_connected h₁ h₂ h₃ (fun y => w y false ∈ S) ?_ x hx)
  intro d hd' y hy hz
  obtain ⟨j,k,e⟩ := h.across d hd' y (sub hy) (sub hz)
  exact (local_eq y hy j).symm.trans ((transfer hy e).trans (local_eq _ hz k))

end DiamondDimerizationEntropy.Grid3
