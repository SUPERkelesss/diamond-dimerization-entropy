module

public import DiamondDimerizationEntropy.TranslationLimit

/-!
For any choice of cell representatives, the boundary cost is at most
log 2 per outgoing crossing edge. A section is the geometric application.
The estimate even allows arbitrary labels by integer triples.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 PhysicalBoxes OpenRouting Finset Filter Topology
noncomputable section

variable {G T : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype T] [DecidableEq T] [Nonempty T]
  (P : Pattern T) (φ : Cell →+ G)

omit [Fintype G] [DecidableEq G] in
theorem tensor_large :
    Large (fun i => φ.prod (rect (i+1))) := by
  intro r
  filter_upwards [eventually_ge_atTop (2*r)] with i hi
  intro x hx y hy e
  exact rect_embedded (show 2*r < i+1 by omega) hx hy (congrArg Prod.snd e)

/-- Each slot corresponds to one bond starting at a V atom. -/
def crossings (c : G → Cell) : Finset (Slot (G × T)) :=
  univ.filter fun p => c (p.1.1 + φ (delta P p.1.2 p.2)) ≠ c p.1.1 + delta P p.1.2 p.2

theorem crossing_bound (c : G → Cell) :
    |rate P φ - ThermodynamicLimit.entropy P| ≤
      (crossings P φ c).card * Real.log 2 / (2 * (Fintype.card T : ℝ) * Fintype.card G) := by
  rw [abs_sub_comm]
  apply le_of_tendsto (((tendsto P (tensor_large φ)).sub_const (rate P φ)).abs)
  filter_upwards with i
  apply seam_rate P φ (rect (i+1)) (rect (i+1) ∘ c)
  intro x d k h
  simp [crossings] at h
  simp only [Function.comp_apply,h,map_add]

/-- The finite-size estimate, in the original simple-graph normalization. -/
theorem finite_error (c : G → Cell) (a : Distinct P) (b : Embedded φ 1) :
    |Real.log (D (graphOf P φ)) / (Nat.card (Bool × G × T) : ℝ) -
      ThermodynamicLimit.entropy P| ≤
      (crossings P φ c).card * Real.log 2 / (Nat.card (Bool × G × T) : ℝ) := by
  rw [rate_eq P φ a b]
  refine (crossing_bound P φ c).trans_eq ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  push_cast
  ring

end
end DiamondDimerizationEntropy.Translation
