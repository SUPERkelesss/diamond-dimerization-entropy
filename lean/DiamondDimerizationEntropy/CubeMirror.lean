module

public import DiamondDimerizationEntropy.CubeView

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

/-- The lower half of a cubic stack, viewed from the common plane.
Reversing all three coordinates and interchanging the two colours
preserves each of the four edge directions. -/
def reversed (X : Block m) : View m := fun x y z t k =>
  bit X x.rev y.rev z.rev (!t) k

theorem rev_cast (u : Fin (2*m)) : u.castSucc.rev = u.rev.succ := by
  ext; simp [Fin.rev]; omega
theorem rev_succ (u : Fin (2*m)) : u.succ.rev = u.rev.castSucc := by
  ext; simp [Fin.rev]

theorem reversed_inside (X : Block m) : Inside (reversed X) where
  total_one _ _ _ _ := (inside X).total_one _ _ _ _
  stay _ _ _ := ((inside X).stay _ _ _).symm
  east x y z := by
    rw [reversed,reversed,rev_cast,rev_succ]
    exact ((inside X).east _ _ _).symm
  north x y z := by
    rw [reversed,reversed,rev_cast,rev_succ]
    exact ((inside X).north _ _ _).symm
  up x y z := by
    rw [reversed,reversed,rev_cast,rev_succ]
    exact ((inside X).up _ _ _).symm

def mirror (X : Block m) := build _ (reversed_inside X)

@[simp] theorem bit_mirror (X : Block m) : bit (mirror X) = reversed X :=
  bit_build _ _

theorem mirror_twice : Function.Involutive (mirror (m:=m)) := by
  intro X
  apply bit_inj
  funext x y z t k
  simp [mirror,reversed]

def turn (f : Face m → ℝ) : Face m → ℝ := fun a => f fun p => a (p.1.rev,p.2.rev)
def ceiling (X : Block m) : Face m := fun p => bit X p.1 p.2 (Fin.last _) false 3

theorem turn_twice (f : Face m → ℝ) : turn (turn f) = f := by
  funext a
  simp [turn]

theorem ceiling_sum (f : Face m → ℝ) : (∑ X : Block m, f (ceiling X)) = (P m).full (turn f) := by
  rw [← Equiv.sum_comp mirror_twice.toPerm (fun X => f (ceiling X))]
  apply sum_congr rfl
  intro X _
  change f (ceiling (mirror X)) = turn f (floorFace X)
  unfold ceiling turn floorFace
  simp [reversed]

end
end DiamondDimerizationEntropy.CubicWindow
