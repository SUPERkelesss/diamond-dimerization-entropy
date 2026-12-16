module

public import DiamondDimerizationEntropy.Rewire
public import DiamondDimerizationEntropy.TileWiring

/-! An edge class remembers its layer inside the stacking period and
its bond direction. Cutting a periodic sample into periodic subboxes
changes none of the classes of the edges incoming to any vertex. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PhysicalBoxes
open Rewire OpenRouting TorusGeometry NetworkCopies Layers
noncomputable section

variable {D : Type} (P : Pattern D)
  {a b h : ℕ} [NeZero a] [NeZero b] [NeZero h]

def tag (p : Slot (Site D a b h)) := (p.1.1.2,p.2)

def move (z : Fin h) (q : Q a b) : Equiv.Perm (Site D a b h) :=
  ((Equiv.addRight z).prodCongr (Equiv.refl D)).prodCongr (Equiv.addRight q)

omit [NeZero a] [NeZero b] in
theorem offset_add (d : D) (j : Fin 3) (x q : Q a b) :
    offsets P a b d j (x+q) = offsets P a b d j x + q := by
  cases hs : P.sign d <;>
    simp [offsets,hs,TorusGeometry.positive,negative,reverse,Equiv.addRight,add_right_comm]

omit [NeZero a] [NeZero b] in
theorem translate (z : Fin h) (q : Q a b) :
    Symmetry (graph P a b h) (move z q) := by
  rintro ⟨⟨⟨i,d⟩,x⟩,k⟩
  cases k using Fin.cases
  · cases hs : P.carry d <;>
      simp [act,move,graph,route,next,hs,Equiv.addRight,finRotate_apply,add_right_comm]
  · simp [act,move,graph,route,offset_add]

omit [NeZero a] [NeZero b] in
theorem homogeneous : Orbits (graph P a b h) tag := by
  rintro ⟨⟨⟨i,d⟩,x⟩,k⟩ ⟨⟨⟨j,d'⟩,y⟩,l⟩ eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (d,k) = (d',l) from eq)
  refine ⟨move (j-i) (y-x),translate _ _ _,?_⟩
  simp [move,act]

theorem preserve (u v w a b h : ℕ) [NeZero u] [NeZero v] [NeZero w]
    [NeZero a] [NeZero b] [NeZero h] (p : Slot (Site D (u*a) (v*b) (w*h))) :
    tag ((graph P (u*a) (v*b) (w*h)).symm
      (rename (divide D u v w a b h) (copies (Copies u v w) (graph P a b h)) p)) =
    tag p := by
  rcases p with ⟨⟨⟨i,d⟩,q⟩,k⟩
  cases k using Fin.cases <;> simp [tag,rename_apply,copies_apply,divide,graph,route,next]

end
end DiamondDimerizationEntropy.PhysicalBoxes
