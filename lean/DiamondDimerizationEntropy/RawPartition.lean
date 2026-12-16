module

public import DiamondDimerizationEntropy.BlockAction
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow (Foot W)
open Prism
variable {R : ℕ}

def plus : ℕ → Bool := fun _ => true

theorem regular (d : ℕ) : Regular plus d := fun _ _ _ _ => rfl

def cell (m k : ℕ) (p : Raw) : Cell := (p.1-m,p.2-m,(k:ℤ)-m)
def raw (m : ℕ) (a : Cell) : Raw := (a.1+m,a.2.1+m)
def heightOf (m : ℕ) (a : Cell) : ℕ := (a.2.2+(m:ℤ)).toNat

@[simp] theorem raw_cell (m k : ℕ) (p : Raw) : raw m (cell m k p) = p := by simp [cell,raw]

@[simp] theorem height_cell (m k : ℕ) (p : Raw) : heightOf m (cell m k p) = k := by
  simp [heightOf,cell]

theorem cell_xyz {a : Cell} (h : a ∈ cube 0 m) :
    cell m (heightOf m a) (raw m a) = a := by
  simp [mem_cube,abs_le] at h
  ext <;> simp [cell,heightOf,raw]; omega

theorem cell_iff (m k : ℕ) (p : Raw) :
    cell m k p ∈ cube 0 m ↔ k < width m ∧ p ∈ square (width m) := by
  simp [mem_cube,cell,abs_le,mem_square,width]
  omega

theorem xyz_mem {a : Cell} (h : a ∈ cube 0 m) :
    heightOf m a < width m ∧ raw m a ∈ square (width m) :=
  (cell_iff _ _ _).mp (by rw [cell_xyz h]; exact h)

def node (m k : ℕ) (p : Raw) : Tile m :=
  if h : cell m k p ∈ cube 0 m then ⟨_,h⟩ else ⟨0,by simp [mem_cube]⟩

theorem node_ok {k : ℕ} {p : Raw} (hk : k < width m) (hp : p ∈ square (width m)) :
    (node m k p).val = cell m k p := by
  rw [node,dite_eq_left ((cell_iff _ _ _).mpr ⟨hk,hp⟩)]

def centers (m d : ℕ) (i : Index R R) : Cell :=
  (base i.2.1.val d-m,base i.2.2.val d-m,base i.1.val d-m)

theorem exact_cell (m : ℕ) (i : Index R R) (y : Tile d) :
    centers m d i + y.val = cell m (level i y) (pos plus i y) := by
  ext <;> simp [cell,centers,pos,Prism.sign,plus,level_eq] <;> ring

def split (h : width m = R * width d) : Partition m d (Index R R) where
  center := centers m d
  inj := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change centers m d i + x.val = centers m d j + y.val at eq
    rw [exact_cell,exact_cell] at eq
    apply place_inj plus
    exact Prod.ext (by simpa [place] using congrArg (heightOf m) eq) (by simpa [place] using congrArg (raw m) eq)
  into i x hx := by
    change centers m d i + (⟨x,hx⟩ : Tile d).val ∈ cube 0 m
    rw [exact_cell,cell_iff,h]
    exact ⟨level_lt _ _,pos_mem _ _ _⟩
  onto a ha := by
    have b := xyz_mem ha
    rw [h] at b
    have p : (heightOf m a,raw m a) ∈ Prism.box (R*width d) (R*width d) :=
      mem_product.mpr ⟨mem_range.mpr b.1,b.2⟩
    rw [← image_place plus] at p
    obtain ⟨⟨i,x⟩,_,e⟩ := mem_image.mp p
    simp only [place,Prod.mk.injEq] at e
    exact ⟨i,x,by rw [exact_cell,e.1,e.2,cell_xyz ha]⟩

theorem location (h : width m = R * width d) (i : Index R R) (x : Tile d) :
    node m (level i x) (pos plus i x) = (split h).pack.loc (i,x) := by
  apply Subtype.ext
  rw [node_ok (by rw [h]; exact level_lt _ _) (by rw [h]; exact pos_mem _ _ _)]
  exact (exact_cell _ _ _).symm

def coord (q : Foot m) : Raw := (q.1.val,q.2.val)
def prices (m : ℕ) (g : Raw → ℝ) : Prices m := fun q => g (coord q)

theorem coord_mem (q : Foot m) : coord q ∈ square (width m) := by
  simp only [mem_square,coord,width]
  exact ⟨⟨by positivity,by exact_mod_cast q.1.isLt⟩,⟨by positivity,by exact_mod_cast q.2.isLt⟩⟩

theorem coord_inj : Function.Injective (coord (m:=m)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  simp [coord] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem square_sum (m : ℕ) (f : Raw → ℝ) :
    (∑ p ∈ square (width m), f p) = ∑ q : Foot m, f (coord q) := by
  have e : square (width m) = univ.image (coord (m:=m)) := by
    symm
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => coord_mem _) ?_
    rw [card_square,card_image_of_injective _ coord_inj]
    simp [Foot,Honey.Side,width]
  rw [e,sum_image coord_inj.injOn]

theorem at_bottom (v : Foot m) : ((node m 0 (coord v),true),(3:Fin 4)) = basePort v := by
  refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
  rw [node_ok (Nat.succ_pos _) (coord_mem _)]
  rfl

end
end DiamondDimerizationEntropy.Blocks
