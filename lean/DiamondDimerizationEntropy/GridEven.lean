module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridEven.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridApprox
public import DiamondDimerizationEntropy.GridUniform
public import DiamondDimerizationEntropy.GridPatch
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3
noncomputable section

def profile (a : Fin 4 → ℝ) (e : Wire) := 2*a e.2

theorem even_approx (a : Fin 4 → ℝ) (b : ∀ i, 0 < a i ∧ a i < 1)
    (h : ∑ i, a i = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Wire → ℝ) (L : ℕ), (∀ D, Feasible (fun _ => true) D 2 2 F) ∧
      (∀ e, F e = 0 ∨ F e = 2) ∧ ∀ d : ℕ, L ≤ d → ∀ (l r : Cell) (m N : ℕ),
        Width l r m N → Quiet (fun _ => true) (pad l r m \ box l r) d (ε*N^3) (F-profile a) := by
  obtain ⟨f,L,law,bin,avg⟩ := approximate a b h (half_pos he)
  let F := fun e => 2*f e
  have even (e : Wire) : F e = 0 ∨ F e = 2 := by
    rcases bin e with eq|eq <;> simp [F,eq]
  refine ⟨F,L,?_,even,?_⟩
  · intro D
    constructor
    · intro x hx
      obtain ⟨out,inc⟩ := law D x hx
      simp only [F,← mul_sum,out,inc]
      norm_num
    · intro e
      rcases even e with eq|eq <;> rw [eq] <;> norm_num
  · intro d hd l r m N width
    apply quiet_uniform _ width he.le
    rintro ⟨s,i⟩ x _
    cases s
    · simpa [osc] using he.le
    · simp only [osc,ite_true,Pi.sub_apply,F,profile,← mul_sub,← mul_sum,
        mul_div_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [avg d hd x i]

end
end DiamondDimerizationEntropy.GridIce
