module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismFill.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismRows

/-! Recover the fractional bond fields from global rows supported
in the test prism. Only the unknown exterior is set to its central
value, so the bottom field remains available for a reward. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Grid3 OpenRouting Finset SurfaceBlocks
open GridIce (diamond Bond)
open OpenRouting.Packing (wire)
noncomputable section
variable {d R T : ℕ} {σ : ℕ → Bool}
  {A : Rows}

def fill (σ : ℕ → Bool) (A : Rows) : Fields d (Index T R) := fun i e =>
  if h : e.val.1 ∈ cube 0 d then
    A (level i ⟨_,h⟩) (pos σ i ⟨_,h⟩) false e.val.2
  else if g : GridIce.dst diamond e.val.2 e.val.1 ∈ cube 0 d then
    A (level i ⟨_,g⟩) (pos σ i ⟨_,g⟩) true e.val.2
  else 1/4

namespace Valid
variable (a : Valid σ (T*width d) (R*width d) A) (reg : Regular σ d)

include a reg in
theorem match_tile (i : Index T R) (x y : Tile d) (j : Fin 4)
    (e : GridIce.dst diamond j x.val = y.val) :
    A (level i x) (pos σ i x) false j = A (level i y) (pos σ i y) true j := by
  cases j using Fin.lastCases with
  | last =>
    obtain ⟨r,t⟩ := above_tile σ i x y e
    rw [r,t]
    exact a.ver _ (by rw [← r]; exact level_lt i y) _ (pos_mem σ i x)
  | cast k =>
    obtain ⟨r,t⟩ := across_tile reg i x y k e
    rw [r,t]
    exact a.hor _ (level_lt i x) _ (pos_mem σ i x) _ (by rw [← t]; exact pos_mem σ i y)

include a reg in
theorem fill_at (i : Index T R) (x : Tile d) (b : Bool) (j : Fin 4) :
    fill σ A i (wire x b j) = A (level i x) (pos σ i x) b j := by
  cases b
  · exact dite_eq_left x.property
  by_cases h : GridIce.src diamond j x.val ∈ cube 0 d
  · exact (dite_eq_left h).trans (a.match_tile reg i ⟨_,h⟩ x j (GridIce.dst_src _ _ _))
  have h' : GridIce.dst diamond j (GridIce.src diamond j x.val) ∈ cube 0 d := by
    rw [GridIce.dst_src]; exact x.property
  have eq : (⟨_,h'⟩ : Tile d) = x := Subtype.ext (GridIce.dst_src _ _ _)
  simp only [fill,wire,ite_true,GridIce.toCell,dite_eq_right h,dite_eq_left h',eq]

include a reg in
theorem feasible : Feasible (fill σ A : Fields d (Index T R)) := by
  intro i
  rw [feasible_rows]
  intro x b
  simp_rw [a.fill_at reg]
  exact a.ok _ (level_lt i x) _ (pos_mem σ i x) _


end Valid
end
end DiamondDimerizationEntropy.Prism
