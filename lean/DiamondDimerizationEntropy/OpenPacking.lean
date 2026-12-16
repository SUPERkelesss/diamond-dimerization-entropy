module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenPacking.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenTable
public import DiamondDimerizationEntropy.SurfaceBlocks

/-! A packing of translated or reflected diamond cubes in a partially
open routing. We keep precisely the within-cube and exterior bonds. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Grid3 GridIce ColorVertex ClosedIce Finset
open PairGraph (total)
open scoped Classical
noncomputable section

abbrev Tile (d : ℕ) := ↥(cube 0 d)

structure Packing (d : ℕ) (I : Type) {N : Type} (r : Routing N) (w : Finset (Slot N)) where
  loc : (I × Tile d) ↪ N
  port : Equiv.Perm (Fin 4)
  bond : ∀ i, ∀ x y : Tile d, ∀ k, GridIce.dst diamond k x.val = y.val →
    (loc (i,x),port k) ∈ w ∧ r (loc (i,x),port k) = (loc (i,y),port k)

namespace Packing
variable {N I : Type} {r : Routing N} {w : Finset (Slot N)} {d : ℕ}
  (P : Packing d I r w)

def Inside (x : N) := ∃ y, P.loc y = x

theorem placed (i : I) (x : Tile d) : P.Inside (P.loc (i,x)) := ⟨_,rfl⟩

def Outer (p : Slot N) := ¬P.Inside p.1 ∧ ¬P.Inside (r p).1

def Inner (p : Slot N) := ∃ i, ∃ x y : Tile d, ∃ k,
  GridIce.dst diamond k x.val = y.val ∧ p = (P.loc (i,x),P.port k)

def kept := w.filter (fun p => P.Inner p ∨ P.Outer p)

theorem mem_kept (p : Slot N) : p ∈ P.kept ↔ p ∈ w ∧ (P.Inner p ∨ P.Outer p) :=
  mem_filter

theorem keeps (i : I) (x y : Tile d) (k : Fin 4)
    (h : GridIce.dst diamond k x.val = y.val) :
    (P.loc (i,x),P.port k) ∈ P.kept :=
  (P.mem_kept _).mpr ⟨(P.bond i x y k h).1,.inl ⟨i,x,y,k,h,rfl⟩⟩

def localRows (x : State N) (i : I) : State (Tile d) :=
  fun a k => x (P.loc (i,a.1),a.2) (P.port k)

theorem local_total (x : State N) (i : I) (a : Tile d) (s : Bool) :
    total (P.localRows x i (a,s)) = total (x (P.loc (i,a),s)) :=
  Equiv.sum_comp P.port (fun k => (x (P.loc (i,a),s) k).toNat)

theorem coherent (x : Filling r P.kept) (i : I) :
    Consistent diamond (cube 0 d) (P.localRows x.val i) := by
  refine ⟨fun a => (P.local_total x.val i a.1 a.2).trans (x.property.1 _),?_⟩
  intro a b k h
  have e := x.property.2 _ (P.keeps i a b k h)
  rw [Linked,(P.bond i a b k h).2] at e
  exact e

def clip (x : State N) : State N :=
  fun a => if P.Inside a.1 then fun _ => false else x a

theorem clip_out (x : State N) (a : N × Bool) (h : ¬P.Inside a.1) :
    P.clip x a = x a := ite_eq_right h

def Outside (x : State N) :=
  (∀ a : N × Bool, P.Inside a.1 → x a = fun _ => false) ∧
  (∀ a : N × Bool, ¬P.Inside a.1 → total (x a) = 1) ∧
  ∀ p ∈ w, P.Outer p → Linked r x p

abbrev Exterior := {x : State N // P.Outside x}

def outsideOf (x : Filling r P.kept) : P.Exterior :=
  ⟨P.clip x.val,by
    refine ⟨fun a h => ite_eq_left h,fun a h => ?_,?_⟩
    · rw [clip,ite_eq_right h]
      exact x.property.1 _
    intro p hp e
    have k := x.property.2 p ((P.mem_kept _).mpr ⟨hp,Or.inr e⟩)
    unfold Linked mark
    rw [P.clip_out _ _ e.1, P.clip_out _ _ e.2]
    exact k⟩

def joinRows (e : State N) (z : I → State (Tile d)) : State N :=
  fun a j => if h : P.Inside a.1 then
    z h.choose.1 (h.choose.2,a.2) (P.port.symm j) else e a j

theorem join_in (e : State N) (z : I → State (Tile d))
    (i : I) (x : Tile d) (s : Bool) (k : Fin 4) :
    P.joinRows e z (P.loc (i,x),s) k = z i (x,s) (P.port.symm k) := by
  have hit := P.placed i x
  rw [joinRows,dite_eq_left hit,P.loc.injective hit.choose_spec]

theorem join_out (e : State N) (z : I → State (Tile d)) (a : N × Bool)
    (h : ¬P.Inside a.1) : P.joinRows e z a = e a := by
  funext k
  exact dite_eq_right h

theorem fetch (e : State N) (z : I → State (Tile d)) (i : I) :
    P.localRows (P.joinRows e z) i = z i := by
  funext a k
  rw [localRows,join_in,Equiv.symm_apply_apply]

theorem join_legal (e : P.Exterior) (z : I → State (Tile d))
    (valid : ∀ i, Consistent diamond (cube 0 d) (z i)) :
    Legal r P.kept (P.joinRows e.val z) := by
  constructor
  · rintro ⟨x,s⟩
    by_cases h : P.Inside x
    · obtain ⟨⟨i,a⟩,rfl⟩ := h
      rw [← P.local_total _ i a s,P.fetch]
      exact (valid i).1 _
    rw [P.join_out _ _ _ h]
    exact e.property.2.1 _ h
  intro p hp
  obtain ⟨wp,⟨i,a,b,k,h,rfl⟩|ex⟩ := (P.mem_kept _).mp hp
  · rw [Linked,(P.bond i a b k h).2]
    simp only [mark,src,dst,P.join_in,Equiv.symm_apply_apply]
    exact (valid i).2 a b k h
  · unfold Linked mark
    rw [P.join_out _ _ _ ex.1,P.join_out _ _ _ ex.2]
    exact e.property.2.2 p wp ex

end Packing
end
end DiamondDimerizationEntropy.OpenRouting
