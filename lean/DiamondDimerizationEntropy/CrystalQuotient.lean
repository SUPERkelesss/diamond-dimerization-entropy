module

public import DiamondDimerizationEntropy.CrystalNearest
public import DiamondDimerizationEntropy.TranslationStrict
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
A geometric version of the entropy theorem. Start from the ideal crystal
positions and their Euclidean nearest-neighbour simple graph. Take its
image under the projection identifying translates by the period lattice.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Crystal
open Grid3 PhysicalBoxes Translation Filter Topology
noncomputable section

variable {G T : Type} [AddCommGroup G] {S : Geometry T} {P : Pattern T}
  (h : Realizes S P) (φ : Cell →+ G)

def project (v : Atoms T) : Bool × G × T := (v.1,φ v.2.1,v.2.2)

include h in
theorem image_adj {u v : Atoms T} (e : (nearest S).Adj u v) :
    (graphOf P φ).Adj (project φ u) (project φ v) := by
  have forward (x y : Cell) (d t : T) (a : (nearest S).Adj (false,x,d) (true,y,t)) :
      (graphOf P φ).Adj (false,φ x,d) (true,φ y,t) := by
    obtain ⟨k,rfl,rfl⟩ := (opposite h x y d t).mp a
    exact (Translation.bonds P φ _ _ _ _).mpr ⟨k,map_add _ _ _,rfl⟩
  rcases u with ⟨s,x,d⟩
  rcases v with ⟨r,y,t⟩
  cases s <;> cases r
  · exact (e.1 (congrArg (Prod.mk false) (same_color h x y d t _ e.2))).elim
  · exact forward x y d t e
  · exact (forward y x t d e.symm).symm
  exact (e.1 (congrArg (Prod.mk true) (same_color h x y d t _ e.2))).elim

include h in
theorem map_nearest (sur : Function.Surjective φ) :
    (nearest S).map (project φ) = graphOf P φ := by
  ext a b
  rw [SimpleGraph.map_adj']
  constructor
  · rintro ⟨_,u,v,e,rfl,rfl⟩
    exact image_adj h φ e
  intro e
  refine ⟨e.ne,?_⟩
  obtain ⟨⟨⟨x,d⟩,k⟩,p⟩ := e
  obtain ⟨z,rfl⟩ := sur x
  have l : (nearest S).Adj (false,z,d) (true,z+delta P d k,Translation.phase P k d) :=
    (opposite h _ _ _ _).mpr ⟨k,rfl,rfl⟩
  have m : project φ (true,z+delta P d k,Translation.phase P k d) =
      (true,φ z + φ (delta P d k),Translation.phase P k d) :=
    congrArg (fun q => (true,q,Translation.phase P k d)) (map_add φ _ _)
  rcases p with p|p
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    exact ⟨_,_,l.symm,m,rfl⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
  exact ⟨_,_,l,rfl,m⟩

def periodic (S : Geometry T) (L : AddSubgroup Cell) : SimpleGraph (Bool × (Cell ⧸ L) × T) :=
  (nearest S).map (project (QuotientAddGroup.mk' L))

include h in
theorem periodic_eq (L : AddSubgroup Cell) : periodic S L = quotient P L :=
  map_nearest h _ (QuotientAddGroup.mk'_surjective L)

/-- The two nearest-neighbour entropies per atom, for arbitrary growing
translation periods of the ideal crystals. -/
theorem strict_geometric_entropy :
    ∃ s_h s_c : ℝ, s_h > s_c ∧
    ∀ (L K : ℕ → AddSubgroup Cell) [∀ i, Finite (Cell ⧸ L i)] [∀ i, Finite (Cell ⧸ K i)],
      Expanding L → Expanding K →
      Tendsto (fun i => Real.log (D (periodic hexagonal (L i))) /
        (Nat.card (Bool × (Cell ⧸ L i) × Bool) : ℝ)) atTop (𝓝 s_h) ∧
      Tendsto (fun i => Real.log (D (periodic cubic (K i))) /
        (Nat.card (Bool × (Cell ⧸ K i) × Unit) : ℝ)) atTop (𝓝 s_c) := by
  simp only [periodic_eq hexagonal_valid,periodic_eq cubic_valid]
  exact strict_quotient_entropy

end
end DiamondDimerizationEntropy.Crystal
