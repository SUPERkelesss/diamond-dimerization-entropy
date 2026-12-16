module

public import DiamondDimerizationEntropy.CubeAnchor

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting ClosedIce CayleyCut
open scoped Fin.CommRing

abbrev large (m : ℕ) := m + W m
theorem wide (m : ℕ) : W (large m) = 3*W m := by simp [W,large]; omega

def trim (X : Block (large m)) : Block m := by
  let Z : Bits := fun e => if e ∈ edges diamond (cube 0 m) then X.val e else false
  refine ⟨Z,?_,by intro e he; simp only [Z,he,ite_false]⟩
  intro v hv
  have hw := (mem_nodes _ v).mpr ((cube_mono 0 (Nat.le_add_right m (W m)))
    ((mem_nodes _ _).mp hv))
  have e : row diamond Z v = row diamond X.val v := by
    funext i
    simp only [PairGraph.row,Function.comp_apply,Z,socket_mem diamond _ hv i,ite_true]
  rw [e]
  exact X.property.1 v hw

theorem trim_bit (X : Block (large m)) (e : Wire) (he : e ∈ edges diamond (cube 0 m)) :
    (trim X).val e = X.val e := by simp only [trim,he,ite_true]

def inlay (x : Side m) : Side (large m) := ⟨W m + x.val,by unfold large; omega⟩

theorem trim_view (X : Block (large m)) (x y z : Side m) (t : Bool) (k : Fin 4) :
    bit (trim X) x y z t k = bit X (inlay x) (inlay y) (inlay z) t k := by
  have a : atCell (inlay x) (inlay y) (inlay z) = atCell x y z := by
    simp [atCell,inlay,large]; omega
  unfold bit view
  rw [a,trim_bit _ _ (socket_mem _ _ ((mem_nodes _ _).mpr (at_mem x y z)) _)]

def outer (b : World m n) : World m n := b - move m n (W m) (W m) (W m)

theorem ample (m : ℕ) (h : 2 ≤ n) : W (large m) ≤ A m n := (wide m).le.trans (bound3 m h)

theorem trim_get (b : World m n) (a : Sample m n) (h : 2 ≤ n) :
    trim ((box (outer b) (ample m h)).get a) = (box b (room m n)).get a := by
  apply bit_inj
  funext x y z t k
  rw [trim_view,Chart.bit_get,Chart.bit_get]
  have e : (box (outer b) (ample m h)).atPt (inlay x) (inlay y) (inlay z) =
      (box b (room m n)).atPt x y z := by
    change b - move m n (W m) (W m) (W m) +
      move m n (W m+x.val) (W m+y.val) (W m+z.val) = b + move m n x.val y.val z.val
    rw [← move_add m n (W m) (W m) (W m) x.val y.val z.val,← add_assoc,sub_add_cancel]
  simp only [Chart.inspect,e]

end
end DiamondDimerizationEntropy.CubicWindow
