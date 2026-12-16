module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyCube.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsLocked

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Grid3 GridIce Finset

abbrev Side (m : ℕ) := Fin (2*m+1)

variable {m : ℕ}

def atCell (x y z : Side m) : Cell := ((x.val:ℤ)-m,(y.val:ℤ)-m,(z.val:ℤ)-m)

theorem at_mem (x y z : Side m) : atCell x y z ∈ cube 0 m := by
  simp [mem_cube,atCell,abs_le]
  omega

theorem at_inj : Function.Injective
    (fun t : Side m × Side m × Side m => atCell t.1 t.2.1 t.2.2) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simp [atCell] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

theorem at_surj : ∀ u ∈ cube 0 m, ∃ x y z : Side m, atCell x y z = u := by
  rintro ⟨x,y,z⟩ h
  simp [mem_cube,abs_le] at h
  refine ⟨⟨(x+m).toNat, by omega⟩,⟨(y+m).toNat, by omega⟩,⟨(z+m).toNat, by omega⟩,?_⟩
  simp [atCell]
  omega

theorem cube_sum (f : Cell → ℝ) : (∑ u ∈ cube 0 m, f u) =
    ∑ z : Side m, ∑ y : Side m, ∑ x : Side m, f (atCell x y z) := by
  let F := fun t : Side m × Side m × Side m => atCell t.2.2 t.2.1 t.1
  have inj : Function.Injective F := by
    rintro ⟨z,y,x⟩ ⟨w,v,u⟩ h
    have e := at_inj (a₁ := (x,y,z)) (a₂ := (u,v,w)) h
    simp at e
    simp [e]
  have eq : cube 0 m = univ.image F := by
    ext u
    constructor
    · intro h
      obtain ⟨x,y,z,rfl⟩ := at_surj u h
      exact mem_image.mpr ⟨(z,y,x),mem_univ _,rfl⟩
    · intro h
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      exact at_mem _ _ _
  rw [eq,sum_image inj.injOn]
  simp only [Fintype.sum_prod_type,F]

theorem src_eq₁ (x y z : Side m) : src diamond 1 (atCell x y z) =
    (if x = 0 then ((-m:ℤ)-1,(y.val:ℤ)-m,(z.val:ℤ)-m)
     else atCell (x-1) y z) := by
  split
  next h => subst x; simp [src,off,diamond,e1,atCell]
  next h =>
    have hn : x.val ≠ 0 := fun e => h (Fin.ext e)
    simp [src,off,diamond,e1,atCell,Fin.val_sub_one_of_ne_zero h]
    omega

theorem src_eq₂ (x y z : Side m) : src diamond 2 (atCell x y z) =
    (if y = 0 then ((x.val:ℤ)-m,(-m:ℤ)-1,(z.val:ℤ)-m)
     else atCell x (y-1) z) := by
  split
  next h => subst y; simp [src,off,diamond,e2,atCell]
  next h =>
    have hn : y.val ≠ 0 := fun e => h (Fin.ext e)
    simp [src,off,diamond,e2,atCell,Fin.val_sub_one_of_ne_zero h]
    omega

theorem src_eq₃ (x y z : Side m) : src diamond 3 (atCell x y z) =
    (if z = 0 then ((x.val:ℤ)-m,(y.val:ℤ)-m,(-m:ℤ)-1)
     else atCell x y (z-1)) := by
  split
  next h => subst z; simp [src,off,e3,atCell]
  next h =>
    have hn : z.val ≠ 0 := fun e => h (Fin.ext e)
    simp [src,off,e3,atCell,Fin.val_sub_one_of_ne_zero h]
    omega

end DiamondDimerizationEntropy.Honey
