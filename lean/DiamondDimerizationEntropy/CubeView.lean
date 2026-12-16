module

public import DiamondDimerizationEntropy.HoneyRead
public import DiamondDimerizationEntropy.SurfaceBlocks
public import DiamondDimerizationEntropy.WindowLimit
import Mathlib.Tactic.FinCases
/-! Free cubic windows. Each site carries the occupancy of the four
incident bonds. The five exposed faces and the bottom are read separately. -/

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

abbrev W (m : ℕ) := 2*m+1
abbrev Foot (m : ℕ) := Side m × Side m
abbrev Face (m : ℕ) := Foot m → Bool
abbrev Wall (m : ℕ) := Fin 5 × Foot m → Bool

def bit (X : Block m) : View m := view X.val

def wall (X : Block m) : Wall m := fun ⟨i,x,y⟩ =>
  ![bit X x y (Fin.last _) false 3,
    bit X 0 x y true 1,bit X (Fin.last _) x y false 1,
    bit X x 0 y true 2,bit X x (Fin.last _) y false 2] i

def floorFace (X : Block m) : Face m := fun ⟨x,y⟩ => bit X x y 0 true 3
def P (m : ℕ) : Window (Block m) (Face m) (Wall m) := ⟨floorFace,wall⟩

theorem face_card : Fintype.card (Face m) = 2^(W m ^ 2) := by
  simp [Face,Foot,Side,W,sq]

theorem wall_card : Fintype.card (Wall m) = 2^(5 * W m ^ 2) := by
  simp [Wall,Foot,Side,W,sq]

structure Inside (v : View m) : Prop where
  total_one : ∀ x y z t, total (v x y z t) = 1
  stay : ∀ x y z, v x y z false 0 = v x y z true 0
  east : ∀ (x : Fin (2*m)) y z, v x.castSucc y z false 1 = v x.succ y z true 1
  north : ∀ x (y : Fin (2*m)) z, v x y.castSucc z false 2 = v x y.succ z true 2
  up : ∀ x y (z : Fin (2*m)), v x y z.castSucc false 3 = v x y z.succ true 3

theorem inside (X : Block m) : Inside (bit X) where
  total_one x y z t := X.property.1 (atCell x y z,t) ((mem_nodes _ _).mpr (at_mem x y z))
  stay x y z := by simp [bit,view,socket,src,off]
  east x y z := by
    symm; apply view_ok; simp [src,off,diamond,e1,atCell]; omega
  north x y z := by
    symm; apply view_ok; simp [src,off,diamond,e2,atCell]; omega
  up x y z := by
    symm; apply view_ok; simp [src,off,e3,atCell]; omega

theorem Inside.ok {v : View m} (h : Inside v) : Consistent v := by
  intro x y z a b c i eq
  fin_cases i <;> simp [src,off,diamond,e1,e2,e3,atCell] at eq
  · obtain ⟨rfl,rfl,rfl⟩ : x = a ∧ y = b ∧ z = c := by
      refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;> omega
    exact (h.stay _ _ _).symm
  · obtain ⟨rfl,rfl⟩ : y = b ∧ z = c := by
      refine ⟨Fin.ext ?_,Fin.ext ?_⟩ <;> omega
    let u : Fin (2*m) := ⟨a.val,by omega⟩
    rw [show x = u.succ by ext; simp [u]; omega,show a = u.castSucc by rfl]
    exact (h.east _ _ _).symm
  · obtain ⟨rfl,rfl⟩ : x = a ∧ z = c := by
      refine ⟨Fin.ext ?_,Fin.ext ?_⟩ <;> omega
    let u : Fin (2*m) := ⟨b.val,by omega⟩
    rw [show y = u.succ by ext; simp [u]; omega,show b = u.castSucc by rfl]
    exact (h.north _ _ _).symm
  · obtain ⟨rfl,rfl⟩ : x = a ∧ y = b := by
      refine ⟨Fin.ext ?_,Fin.ext ?_⟩ <;> omega
    let u : Fin (2*m) := ⟨c.val,by omega⟩
    rw [show z = u.succ by ext; simp [u]; omega,show c = u.castSucc by rfl]
    exact (h.up _ _ _).symm

theorem Inside.to_block {v : View m} (h : Inside v) : ∃ X : Block m, bit X = v := by
  obtain ⟨X,e,hX⟩ := realize v h.ok
  refine ⟨⟨X,?_,hX⟩,e⟩
  rintro ⟨u,t⟩ hu
  obtain ⟨x,y,z,rfl⟩ := at_surj u ((mem_nodes _ (u,t)).mp hu)
  change total (view X x y z t) = 1
  rw [e,h.total_one]

theorem bit_inj : Function.Injective (bit (m:=m)) := fun _ _ => view_inj _ _

def build (v : View m) (h : Inside v) : Block m := h.to_block.choose

@[simp] theorem bit_build (v : View m) (h : Inside v) : bit (build v h) = v :=
  h.to_block.choose_spec

end
end DiamondDimerizationEntropy.CubicWindow
