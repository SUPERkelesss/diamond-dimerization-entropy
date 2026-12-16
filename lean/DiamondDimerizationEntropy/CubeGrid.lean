module

public import DiamondDimerizationEntropy.CubeView

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting TorusGeometry
abbrev A (m n : ℕ) := axis (W m) n
abbrev Layer (m n : ℕ) := Q (A m n) (A m n)
abbrev Sheet (m n : ℕ) := Slab (dirs (W m) n) (2*m)
abbrev Index (n : ℕ) := Fin (n+1)

def strand (m n : ℕ) : (Index n × Side m) ≃ ZMod (A m n) :=
  finProdFinEquiv.trans (ZMod.finEquiv _).toEquiv

theorem strand_succ (i : Index n) (x : Fin (2*m)) :
    strand m n (i,x.castSucc) + 1 = strand m n (i,x.succ) := by
  change ZMod.finEquiv _ (level i x.castSucc) + 1 = ZMod.finEquiv _ (level i x.succ)
  rw [← step_level,finRotate_apply,map_add,map_one]

theorem strand_end (i : Index n) :
    strand m n (i,Fin.last _) + 1 = strand m n (finRotate _ i,0) := by
  change ZMod.finEquiv _ (level i (Fin.last _)) + 1 = ZMod.finEquiv _ (level (finRotate _ i) _)
  rw [← end_level,finRotate_apply,map_add,map_one]

def pos (i : countTiles n) (x y : Side m) : Layer m n :=
  (strand m n (i.1,x),strand m n (i.2,y))

theorem pos_surj (p : Layer m n) : ∃ i x y, pos i x y = p := by
  rcases p with ⟨a,b⟩
  obtain ⟨⟨i,x⟩,rfl⟩ := (strand m n).surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := (strand m n).surjective b
  exact ⟨(i,j),x,y,rfl⟩

abbrev shift (m n : ℕ) := dirs (W m) n

theorem alongX (i : countTiles n) (x : Fin (2*m)) (y : Side m) :
    shift m n 1 (pos i x.castSucc y) = pos i x.succ y := by
  exact Prod.ext (strand_succ i.1 x) (add_zero _)

theorem acrossX (i : countTiles n) (y : Side m) :
    shift m n 1 (pos i (Fin.last _) y) = pos (finRotate _ i.1,i.2) 0 y := by
  exact Prod.ext (strand_end i.1) (add_zero _)

theorem alongY (i : countTiles n) (x : Side m) (y : Fin (2*m)) :
    shift m n 2 (pos i x y.castSucc) = pos i x y.succ := by
  exact Prod.ext (add_zero _) (strand_succ i.2 y)

theorem acrossY (i : countTiles n) (x : Side m) :
    shift m n 2 (pos i x (Fin.last _)) = pos (i.1,finRotate _ i.2) x 0 := by
  exact Prod.ext (add_zero _) (strand_end i.2)

theorem flat (p : Layer m n) : shift m n 0 p = p := add_zero _

/-- Grid port 3 is vertical. In the transfer matrix this port has label 0. -/
def link := finRotate 4

def scan (i : countTiles n) (a : Sheet m n) : View m :=
  fun x y z t k => a.val ((z,pos i x y),t) (link k)

theorem step (a : Sheet m n) (p : Layer m n) (z : Side m) (k : Fin 3) :
    a.val ((z,p),false) k.succ = a.val ((z,shift m n k p),true) k.succ := by
  have h := a.property.2 _ (horizontal z p k univ)
  rw [Linked,across] at h
  exact h

theorem scan_inside (i : countTiles n) (a : Sheet m n) : Inside (scan i a) where
  total_one x y z t := by
    unfold scan total
    rw [Equiv.sum_comp link (fun k => (a.val ((z,pos i x y),t) k).toNat)]
    exact a.property.1 _
  stay x y z := by
    have h := step a (pos i x y) z 0
    rw [flat] at h
    exact h
  east x y z := by
    have h := step a (pos i x.castSucc y) z 1
    rw [alongX] at h
    exact h
  north x y z := by
    have h := step a (pos i x y.castSucc) z 2
    rw [alongY] at h
    exact h
  up x y z := by
    have h := a.property.2 _ (ordinary z (pos i x y) univ)
    rw [Linked,successor] at h
    exact h

def read (i : countTiles n) (a : Sheet m n) : Block m := build _ (scan_inside i a)
@[simp] theorem bit_read (i : countTiles n) (a : Sheet m n) : bit (read i a) = scan i a :=
  bit_build _ _

end
end DiamondDimerizationEntropy.CubicWindow
