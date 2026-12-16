module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridBox.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridIce
public import DiamondDimerizationEntropy.GridChart

/-! A finite window. All vertices outside it are joined to one dummy vertex.
All incident edges remain distinct, including boundary stubs. -/

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section
variable (σ : Stack) (D : Finset Cell)

abbrev Wire := Cell × Fin 4
abbrev Vertex (D : Finset Cell) := Option (↥D × Bool)

def edges : Finset Wire :=
  (D ×ˢ univ) ∪ (D ×ˢ (univ : Finset (Fin 4))).image
    (fun p => (src σ p.2 p.1,p.2))

abbrev Bond := ↥(edges σ D)

@[simp] theorem mem_edges (e : Wire) :
    e ∈ edges σ D ↔ e.1 ∈ D ∨ dst σ e.2 e.1 ∈ D := by
  rcases e with ⟨x,i⟩
  rw [edges,mem_union,mem_product,mem_image]
  simp only [mem_product,mem_univ,and_true,Prod.mk.injEq]
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨⟨y,j⟩,hy,e,rfl⟩
    dsimp only at e hy
    rw [← e,dst_src]
    exact hy
  · exact fun h => ⟨(dst σ i x,i),h,src_dst σ i x,rfl⟩

def site (x : Cell) (a : Bool) : Vertex D :=
  if hx : x ∈ D then some (⟨x,hx⟩,a) else none

def loc : Vertex D → Cell
  | some (x,_) => x
  | none => 0

theorem site_loc {x : Cell} (hx : x ∈ D) (a : Bool) : loc D (site D x a) = x := by
  simp [site,hx,loc]

theorem site_eq {x : Cell} {a : Bool} (hx : x ∈ D) (y : Cell) (b : Bool) :
    site D y b = site D x a ↔ y = x ∧ b = a := by
  by_cases hy : y ∈ D
  · simp [site,hx,hy,Subtype.ext_iff]
  · simp [site,hx,hy,show y ≠ x by rintro rfl; contradiction]

def tail (e : Bond σ D) : Vertex D := site D e.val.1 false
def head (e : Bond σ D) : Vertex D := site D (dst σ e.val.2 e.val.1) true

def fromCell (x : ↥D) (i : Fin 4) : Bond σ D :=
  ⟨(x.val,i),(mem_edges σ D _).mpr (Or.inl x.property)⟩

def toCell (x : ↥D) (i : Fin 4) : Bond σ D :=
  ⟨(src σ i x.val,i),(mem_edges σ D _).mpr (Or.inr (by simp))⟩

@[simp] theorem tail_fromCell (x : ↥D) (i : Fin 4) :
    tail σ D (fromCell σ D x i) = site D x.val false := rfl

@[simp] theorem head_toCell (x : ↥D) (i : Fin 4) :
    head σ D (toCell σ D x i) = site D x.val true := by
  simp only [head,toCell,dst_src]

theorem tail_eq (x : ↥D) (e : Bond σ D) :
    tail σ D e = site D x.val false ↔ e = fromCell σ D x e.val.2 := by
  rw [tail,site_eq D x.property]
  simp [Subtype.ext_iff,fromCell,Prod.ext_iff]

theorem head_eq (x : ↥D) (e : Bond σ D) :
    head σ D e = site D x.val true ↔ e = toCell σ D x e.val.2 := by
  rw [head,site_eq D x.property]
  rw [and_iff_left rfl,Subtype.ext_iff]
  conv_rhs => rw [Prod.ext_iff]
  change _ ↔ e.val.1 = src σ e.val.2 x.val ∧ e.val.2 = e.val.2
  rw [and_iff_left rfl]
  exact ⟨fun h => by rw [← h,src_dst],fun h => by rw [h,dst_src]⟩

theorem tail_ne (x : ↥D) (e : Bond σ D) : tail σ D e ≠ site D x.val true :=
  fun h => Bool.false_ne_true ((site_eq D x.property _ _).mp h).2

theorem head_ne (x : ↥D) (e : Bond σ D) : head σ D e ≠ site D x.val false :=
  fun h => Bool.false_ne_true ((site_eq D x.property _ _).mp h).2.symm

theorem degree (x : ↥D) (a : Bool) :
    (touch (tail σ D) (head σ D) {site D x.val a}).card ≤ 4 := by
  let g := if a then toCell σ D x else fromCell σ D x
  have sub : touch (tail σ D) (head σ D) {site D x.val a} ⊆ univ.image g := by
    intro e he
    simp only [mem_touch,mem_singleton] at he
    apply mem_image.mpr
    refine ⟨e.val.2,mem_univ _,?_⟩
    cases a
    · exact ((tail_eq σ D x e).mp (he.resolve_right (head_ne σ D x e))).symm
    · exact ((head_eq σ D x e).mp (he.resolve_left (tail_ne σ D x e))).symm
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem chart : Chart (tail σ D) (head σ D) (site D) (loc D) D := by
  refine ⟨fun _ hx => site_loc D hx,?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨fromCell σ D ⟨x,hx⟩ 0,.inl ⟨rfl,by simp [head,fromCell]⟩⟩
  · intro d hd x hx hy
    obtain ⟨i,e|e⟩ := forward σ d hd x
    · exact ⟨false,true,fromCell σ D ⟨x,hx⟩ i,.inl ⟨rfl,by simp [head,fromCell,e]⟩⟩
    · exact ⟨true,false,fromCell σ D ⟨_,hy⟩ i,.inr ⟨rfl,by simp [head,fromCell,e]⟩⟩
  · intro v hv
    obtain ⟨x,hx,a,rfl⟩ := mem_packet.mp hv
    exact degree σ D ⟨_,hx⟩ a
  · rintro x hx i v ⟨e,⟨he,rfl⟩|⟨rfl,he⟩⟩
    · have q := ((site_eq D hx _ _).mp he).1
      exact ⟨_,q ▸ dst_mem σ e.val.2 e.val.1,true,rfl⟩
    · have q := ((site_eq D hx _ _).mp he).1
      exact ⟨_,q ▸ symm_mem_cube (dst_mem σ e.val.2 e.val.1),false,rfl⟩

end

end DiamondDimerizationEntropy.GridIce
