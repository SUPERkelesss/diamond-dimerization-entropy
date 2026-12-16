module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridTwoLines.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridMixedLines
public import DiamondDimerizationEntropy.GridMixed

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

theorem two_lines {l₁ r₁ l₂ r₂ l₃ r₃ : ℤ} (S T B : Finset Cell)
    (hS : S ⊆ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃)
    (hT : T ⊆ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃)
    (h₀ : ∀ x ∈ S, x ∈ T → x ∈ B)
    (adj : ∀ d ∈ ({e1,e2,e3} : Finset Cell),
      ∀ x ∈ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃,
        x+d ∈ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃ →
        x ∉ B → x+d ∉ B → (x ∈ S ↔ x+d ∈ S))
    (n : ℕ) (h₁ : (Icc l₁ r₁).card ≤ n) (h₂ : (Icc l₂ r₂).card ≤ n)
    (h₃ : (Icc l₃ r₃).card ≤ n) :
    S.card*T.card ≤ 3*B.card*n^4 := by
  refine mixed _ _ _ S T B hS hT ?_ n h₁ h₂ h₃
  intro p hp q hq
  by_cases e : q ∈ S
  · exact .inr (.inr ⟨q.2.2,h₀ q e hq⟩)
  refine mixed_lines B (fun x => decide (x ∈ S)) ?_ (hS hp) (hT hq) (by simp [hp,e])
  intro d hd x hx hy bx by'
  simp only [adj d hd x hx hy bx by']

end DiamondDimerizationEntropy.Grid3
