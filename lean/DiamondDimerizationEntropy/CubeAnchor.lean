module

public import DiamondDimerizationEntropy.CubeWorld
public import DiamondDimerizationEntropy.CubeMirror

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting ClosedIce CayleyCut
open scoped Fin.CommRing

theorem move_add (m n x y z u v w : ℕ) :
    move m n x y z + move m n u v w = move m n (x+u) (y+v) (z+w) := by
  simp [move]

def base (m : ℕ) (i : countTiles n) (j : Index n) : World m n :=
  move m n (W m * i.1.val) (W m * i.2.val) (W m * j.val)

theorem level_eq (i : Index n) (x : Side m) :
    (↑(W m * i.val + x.val) : Fin (A m n)) = level i x := by
  have a := (level i x).isLt
  change x.val + W m * i.val < A m n at a
  apply Fin.ext
  rw [Fin.val_natCast,add_comm,Nat.mod_eq_of_lt a]
  rfl

theorem strand_eq (i : Index n) (x : Side m) :
    (↑(W m * i.val + x.val) : ZMod (A m n)) = strand m n (i,x) := by
  have a := congrArg (ZMod.finEquiv (A m n)) (level_eq i x)
  rw [map_natCast] at a
  exact a

theorem room (m n : ℕ) : W m ≤ A m n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem anchored (i : countTiles n) (j : Index n) (x y z : Side m) :
    (box (base m i j) (room m n)).atPt x y z = (level j z,pos i x y) := by
  change move _ _ _ _ _ + move _ _ _ _ _ = _
  rw [move_add]
  exact Prod.ext (level_eq j z) (Prod.ext (strand_eq _ _) (strand_eq _ _))

theorem reading (i : countTiles n) (j : Index n) (a : Sample m n) :
    (box (base m i j) (room m n)).get a = read i (chunk _ a j) := by
  apply bit_inj
  rw [Chart.bit_get,bit_read]
  funext x y z t k
  unfold Chart.inspect
  rw [anchored]
  rfl

def below (b : World m n) := b - move m n 0 0 (W m)

theorem separate (b : World m n) (hn : 2 ≤ n) :
    ∀ i ∈ (box b (room m n)).insideSet, i ∉ (box (below b) (room m n)).insideSet := by
  rintro _ ⟨x,y,z,rfl⟩ ⟨u,v,w,e⟩
  change b - move m n 0 0 (W m) + move m n u.val v.val w.val =
    b + move m n x.val y.val z.val at e
  have a : move m n u.val v.val w.val =
      move m n 0 0 (W m) + move m n x.val y.val z.val := by
    exact add_left_cancel (a:=b - move m n 0 0 (W m)) (by rw [e,← add_assoc,sub_add_cancel])
  rw [move_add] at a
  have s := bound3 m hn
  have p : w.val < W m := w.isLt
  have q : z.val < W m := z.isLt
  have t := fin_inject (show w.val < A m n by omega)
    (show W m + z.val < A m n by omega) (congrArg Prod.fst a)
  omega

theorem joined (b : World m n) (a : Sample m n) :
    ceiling ((box (below b) (room m n)).get a) =
      floorFace ((box b (room m n)).get a) := by
  funext p
  rcases p with ⟨x,y⟩
  let z := (box (below b) (room m n)).atPt x y (Fin.last _)
  have matchPt : (finRotate _ z.1,z.2) = (box b (room m n)).atPt x y 0 := by
    rw [finRotate_apply]
    rw [show (z.1 + 1,z.2) = z + move m n 0 0 1 by simp [move,Prod.ext_iff]]
    change b - move m n 0 0 (W m) + move m n x.val y.val (2*m) + _ = _
    rw [add_assoc,move_add]
    simp only [add_zero]
    have a : move m n x.val y.val (2*m+1) =
        move m n 0 0 (W m) + move m n x.val y.val 0 := by
      rw [move_add,zero_add,zero_add,add_zero]
    rw [a,← add_assoc,sub_add_cancel]; rfl
  have h := a.property.2 ((z.1,z.2),0) (mem_univ _)
  change Linked (orbit m n) a.val ((z.1,z.2),0) at h
  rw [Linked] at h
  have up : orbit m n ((z.1,z.2),0) = (((box b (room m n)).atPt x y 0),0) :=
    (rise_stack (shift m n) z.1 z.2).trans (congrArg (fun t => (t,0)) matchPt)
  rw [up] at h
  unfold ceiling floorFace
  rw [Chart.bit_get,Chart.bit_get]
  exact h

end
end DiamondDimerizationEntropy.CubicWindow
