module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridBand.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowSplice
public import DiamondDimerizationEntropy.GridSample
public import DiamondDimerizationEntropy.GridCross
public import DiamondDimerizationEntropy.GridPhase

/-! Verifying the separating-band criterion on the full three-dimensional
two-vertex graph, independently of the signs of its layers. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

open FlowHall
variable {w : Cell → Bool → V} {π : V → Cell} {D : Finset Cell} {u v : Cell}
  {n k : ℕ} {A : Finset E}

theorem band (h : Chart l r w π D) (hd : box u v ⊆ D)
    (h₁ : u.1 < v.1) (h₂ : u.2.1 < v.2.1) (h₃ : u.2.2 < v.2.2)
    (hk : 1944 ≤ k) (space : ∀ x ∈ shell u v, cube x (n+2) ⊆ D)
    (inside : ∀ x ∈ shell u v, touch l r (packet w (cube x (n+1))) ⊆ A) :
    Band l r (packet w (box u v)) A k n := by
  intro S sep
  have different : ¬ ∀ x ∈ shell u v, ∀ i, ∀ e, l e = w x i ∨ r e = w x i →
      (l e ∈ S ↔ r e ∈ S) := by
    intro same
    have mono := phase l r h hd h₁ h₂ h₃ S same
    apply sep
    refine ⟨w u false ∈ S,fun e he => ?_⟩
    obtain ⟨x,hx,i,hit⟩ := crossing l r h hd he
    have rel := same x hx i e hit
    rcases hit with eq|eq
    · rw [← rel,eq]
      exact mono x hx i
    · rw [eq]
      exact mono x hx i
  push Not at different
  obtain ⟨x,hx,i,e,hit,ne⟩ := different
  refine ⟨_,sample l r (h.sub (space x hx)) (inside x hx) hk,?_⟩
  obtain ⟨p,q⟩ := packets_near l r h (hd (mem_filter.mp hx).1) hit
  by_cases hl : l e ∈ S
  · have hr : r e ∉ S := by tauto
    exact ⟨⟨l e,mem_inter.mpr ⟨hl,p⟩⟩,⟨r e,mem_inter.mpr ⟨mem_compl.mpr hr,q⟩⟩⟩
  · have hr : r e ∈ S := by tauto
    exact ⟨⟨r e,mem_inter.mpr ⟨hr,q⟩⟩,⟨l e,mem_inter.mpr ⟨mem_compl.mpr hl,p⟩⟩⟩

end

end DiamondDimerizationEntropy.Grid3
