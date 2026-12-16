module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenTable.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenRouting
public import DiamondDimerizationEntropy.PairTable

/-! The two descriptions of a free unit-law block, by incident bonds
and by two rows of marks at every cell. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Grid3 GridIce PairGraph ColorVertex Finset
noncomputable section

def Consistent (σ : Stack) (D : Finset Cell) (x : State ↥D) :=
  Balanced x ∧ ∀ a b : ↥D, ∀ i, GridIce.dst σ i a.val = b.val →
    x (a,false) i = x (b,true) i

variable {σ : Stack} {D : Finset Cell}

def rows (X : Table σ D) : State ↥D :=
  fun v => row σ X.val (v.1.val,v.2)

@[simp] theorem rows_out (X : Table σ D) (a : ↥D) (i : Fin 4) :
    rows X (a,false) i = X.val (a.val,i) := rfl

@[simp] theorem rows_in (X : Table σ D) (a : ↥D) (i : Fin 4) :
    rows X (a,true) i = X.val (GridIce.src σ i a.val,i) := rfl

theorem rows_consistent (X : Table σ D) : Consistent σ D (rows X) := by
  refine ⟨fun v => X.property.1 (v.1.val,v.2) ((mem_nodes _ _).mpr v.1.property),?_⟩
  intro a b i he
  rw [rows_out,rows_in,← he,src_dst]

def getBond (σ : Stack) (x : State ↥D) (e : Wire) : Bool :=
  if h : e.1 ∈ D then x (⟨e.1,h⟩,false) e.2
  else if h : GridIce.dst σ e.2 e.1 ∈ D then
    x (⟨GridIce.dst σ e.2 e.1,h⟩,true) e.2 else false

private theorem read_row (x : State ↥D) (h : Consistent σ D x)
    (a : ↥D) (s : Bool) :
    row σ (getBond σ x) (a.val,s) = x (a,s) := by
  funext i
  cases s
  · exact dite_eq_left a.property
  change getBond σ x (GridIce.src σ i a.val,i) = _
  by_cases hm : GridIce.src σ i a.val ∈ D
  · exact (dite_eq_left hm).trans
      (h.2 ⟨GridIce.src σ i a.val,hm⟩ a i (dst_src _ _ _))
  · have hx : GridIce.dst σ i (GridIce.src σ i a.val) ∈ D := by rw [dst_src]; exact a.property
    have he : (⟨_,hx⟩ : ↥D) = a := Subtype.ext (dst_src _ _ _)
    simp only [getBond,dite_eq_right hm,dite_eq_left hx,he]

def rowEquiv (σ : Stack) (D : Finset Cell) :
    Table σ D ≃ {x : State ↥D // Consistent σ D x} where
  toFun X := ⟨rows X,rows_consistent X⟩
  invFun x := ⟨getBond σ x.val,by
    refine ⟨?_,?_⟩
    · rintro ⟨a,s⟩ ha
      have hs : a ∈ D := (mem_nodes D _).mp ha
      rw [read_row _ x.property ⟨a,hs⟩ s]
      exact x.property.1 _
    intro e he
    rw [mem_edges,not_or] at he
    simp only [getBond,dite_eq_right he.1,dite_eq_right he.2]⟩
  left_inv X := by
    apply Subtype.ext
    funext e
    change getBond σ (rows X) e = X.val e
    unfold getBond
    split
    · rfl
    split
    · rw [rows_in,src_dst]
    · exact (X.property.2 _ (by rw [mem_edges]; tauto)).symm
  right_inv x := by
    apply Subtype.ext
    funext v
    exact read_row x.val x.property v.1 v.2

end
end DiamondDimerizationEntropy.OpenRouting
