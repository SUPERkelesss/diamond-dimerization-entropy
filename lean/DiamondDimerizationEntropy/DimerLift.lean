module

public import DiamondDimerizationEntropy.DimerDensity
public import DiamondDimerizationEntropy.LiftBounds

/-! Identify the endpoint optimizer with the one in the honeycomb
sine-support inequality, with entropy normalized per two-site cell. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DimerCost
open Set Filter Topology Cylinder AngularCorner PairGraph Prism Mesh FacetStrict
noncomputable section
variable {u v : Pt} {a b g : ℝ}

open Honey Honeycomb

def S (a b c : ℝ) := entropy ![a,b,c,0]

theorem face_mem {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z=1) :
    ![x,y,z,(0:ℝ)] ∈ face := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  rw [Fin.sum_univ_four]
  simpa using h

theorem sine : SineSupport S := by
  intro a b c x y z ha hb hc h hx hy hz h'
  have t : OpenFace ![x,y,z,(0:ℝ)] := by
    refine ⟨face_mem hx.le hy.le hz.le h',?_⟩
    intro i ne
    fin_cases i <;> simp at ne ⊢ <;> constructor <;> linarith
  have p := face_bound (sineField ![x,y,z,0]) (face_mem ha hb hc h)
  rw [← (sine_winner t).2,work,work,Fin.sum_univ_four,Fin.sum_univ_four] at p
  simp [sineField] at p
  unfold S Honeycomb.price
  linarith only [p]

theorem best (hu : u ∈ triangle) (h : u.1 = 0) :
    BestAtDifference S (A u) ((1-A u+u.2)/2) ((1-A u-u.2)/2) := by
  intro x y z hx hy hz tot dif opt
  have d : row u x = ![x,y,z,0] := by
    funext i
    fin_cases i <;> simp [row] <;> linarith
  have m : x ∈ fibre u :=
    (row_mem.mp (d.symm ▸ (face_mem hx hy hz tot).1 : row u x ∈ domain)).2
  symm
  apply F_unique hu m
  rw [F_eq hu,charge,charge,d,show row u (A u) =
    ![A u,(1-A u+u.2)/2,(1-A u-u.2)/2,0] by simp [row,h]]
  exact sub_le_sub_left opt _

theorem lift : StripFlux.Lift A := by
  refine ⟨A_continuous.continuousOn,fun _ h => (A_mem h).1,?_,S,sine,fun _ h => best h⟩
  intro u hu
  have p := (A_mem hu).2
  unfold cap at p
  linarith

end
end DiamondDimerizationEntropy.DimerCost
