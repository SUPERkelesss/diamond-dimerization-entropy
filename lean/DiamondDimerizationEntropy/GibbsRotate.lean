module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsRotate.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsSkew

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
variable {p : Equiv.Perm (Fin 4)} (r : Rotation p)

def pull (X : Bits) (e : Wire) := X (r.A e.1,p e.2)

def rotated (n : ℕ) (X : Bits) := clip (region r n) (pull r X)

theorem rotated_eq {n : ℕ} {x : Cell} (hx : x ∈ region r n) (X : Bits) (i : Fin 4) :
    rotated r n X (x,i) = X (r.A x,p i) := by
  simp [rotated,clip,pull,hx]

private theorem image_src (x : Cell) (i : Fin 4) :
    r.A (src diamond i x) = src diamond (p i) (r.A x + off true (p 0)) := by
  simp only [src,diamond]
  rw [eq_sub_iff_add_eq, ← r.dirs, ← add_assoc, ← r.linear, sub_add_cancel]

theorem rotated_sample (n : ℕ) (X : Table diamond (cube 0 (n+1))) :
    Sample diamond (region r n) (rotated r n X.val) := by
  refine ⟨?_,fun e he => by simp only [rotated,clip,he,ite_false]⟩
  intro v hv
  let y : Node := (if v.2 then r.A v.1 + off true (p 0) else r.A v.1,v.2)
  have hy : y ∈ nodes (cube 0 (n+1)) := by
    apply (mem_nodes _ _).mpr
    have hx := (region_mem r n _).mp ((mem_nodes _ _).mp hv)
    dsimp only [y]
    split
    · apply cube_step hx
      generalize p 0 = i
      fin_cases i <;> simp [mem_cube,off,e1,e2,e3,add_sub_cancel_left]
    · exact cube_mono 0 (Nat.le_succ n) hx
  have e (i : Fin 4) : row diamond (rotated r n X.val) v i = row diamond X.val y (p i) := by
    simp only [row,Function.comp_apply,rotated,clip,socket_mem diamond _ hv i,ite_true,pull]
    cases ht : v.2 <;> simp [socket,y,ht,image_src]
  unfold total
  simp only [e]
  exact (Equiv.sum_comp p (fun i => (row diamond X.val y i).toNat)).trans (X.property.1 y hy)

theorem rotate_energy (n : ℕ) (X : Bits) (h : Tilt) :
    energy (region r n) (h ∘ p) (rotated r n X) = energy (cube 0 n) h X := by
  unfold energy
  refine sum_bij' (fun x _ => r.A x) (fun y _ => r.A.symm y) ?_ ?_ ?_ ?_ ?_
  · exact fun x => (region_mem r n x).mp
  · intro y hy
    simpa only [region_mem,Equiv.apply_symm_apply] using hy
  · exact fun x _ => r.A.symm_apply_apply x
  · exact fun y _ => r.A.apply_symm_apply y
  · intro x hx
    simp only [flow,rotated_eq r hx,Function.comp_apply]
    exact Equiv.sum_comp p (fun i => h i * flow X (r.A x,i))

end DiamondDimerizationEntropy.PairGraph
