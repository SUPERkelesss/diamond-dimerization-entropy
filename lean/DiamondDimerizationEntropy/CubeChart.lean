module

public import DiamondDimerizationEntropy.CubeGrid
public import DiamondDimerizationEntropy.CutRegion

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting ClosedIce CayleyCut
open scoped Classical
variable {N : Type} [Fintype N] [DecidableEq N] {r : Routing N}
abbrev Triple (m : ℕ) := Side m × Side m × Side m

structure Chart (r : Routing N) (m : ℕ) where
  atPt : Side m → Side m → Side m → N
  inj : Function.Injective (fun t : Triple m => atPt t.1 t.2.1 t.2.2)
  stay : ∀ x y z, r (atPt x y z,link 0) = (atPt x y z,link 0)
  east : ∀ (x : Fin (2*m)) y z, r (atPt x.castSucc y z,link 1) = (atPt x.succ y z,link 1)
  north : ∀ x (y : Fin (2*m)) z, r (atPt x y.castSucc z,link 2) = (atPt x y.succ z,link 2)
  up : ∀ x y (z : Fin (2*m)), r (atPt x y z.castSucc,link 3) = (atPt x y z.succ,link 3)

namespace Chart
variable (C : Chart r m)

def inspect (a : Full r) : View m := fun x y z t k => a.val (C.atPt x y z,t) (link k)

omit [DecidableEq N] in
theorem inspect_inside (a : Full r) : Inside (C.inspect a) where
  total_one x y z t := by
    unfold inspect total
    rw [Equiv.sum_comp link (fun k => (a.val (C.atPt x y z,t) k).toNat)]
    exact a.property.1 _
  stay x y z := by
    have h := a.property.2 (C.atPt x y z,link 0) (mem_univ _)
    rw [Linked,C.stay] at h; exact h
  east x y z := by
    have h := a.property.2 (C.atPt x.castSucc y z,link 1) (mem_univ _)
    rw [Linked,C.east] at h; exact h
  north x y z := by
    have h := a.property.2 (C.atPt x y.castSucc z,link 2) (mem_univ _)
    rw [Linked,C.north] at h; exact h
  up x y z := by
    have h := a.property.2 (C.atPt x y z.castSucc,link 3) (mem_univ _)
    rw [Linked,C.up] at h; exact h

def get (a : Full r) : Block m := build _ (C.inspect_inside a)

omit [DecidableEq N] in
@[simp] theorem bit_get (a : Full r) : bit (C.get a) = C.inspect a := bit_build _ _

def insideSet : Set N := {i | ∃ x y z, C.atPt x y z = i}

def data (B : Block m) : State N := fun a k =>
  Function.extend (fun p : Triple m => C.atPt p.1 p.2.1 p.2.2)
    (fun p => bit B p.1 p.2.1 p.2.2 a.2 (link.symm k)) (fun _ => false) a.1

omit [Fintype N] [DecidableEq N] in
theorem data_bit (B : Block m) (x y z : Side m) (t : Bool) (k : Fin 4) :
    C.data B (C.atPt x y z,t) (link k) = bit B x y z t k := by
  have h := C.inj.extend_apply (fun p => bit B p.1 p.2.1 p.2.2 t (link.symm (link k)))
    (fun _ => false) (x,y,z)
  simpa [data] using h

def sidePort : Fin 6 × Foot m → Slot N := fun ⟨i,x,y⟩ =>
  ![(C.atPt (Fin.last _) x y,link 1),
    (C.atPt x (Fin.last _) y,link 2),
    (C.atPt x y (Fin.last _),link 3),
    r.symm (C.atPt 0 x y,link 1),
    r.symm (C.atPt x 0 y,link 2),
    r.symm (C.atPt x y 0,link 3)] i

def boundary := univ.image C.sidePort

omit [Fintype N] in
theorem boundary_card : C.boundary.card ≤ 6*(W m)^2 := by
  refine card_image_le.trans ?_
  simp [Foot,Side,W,sq]

omit [Fintype N] in
theorem fromInside (B : Block m) (p : Slot N) (hp : p ∉ C.boundary)
    (h : p.1 ∈ C.insideSet) : (r p).1 ∈ C.insideSet ∧ Linked r (C.data B) p := by
  rcases p with ⟨i,k⟩
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, C.atPt x y z = i := h
  obtain ⟨k,rfl⟩ := link.surjective k
  fin_cases k
  · change (r (C.atPt x y z, link 0)).1 ∈ C.insideSet ∧ Linked r _ (C.atPt x y z,link 0)
    rw [Linked,C.stay]
    refine ⟨⟨x,y,z,rfl⟩,?_⟩
    simp only [mark,OpenRouting.src,OpenRouting.dst,C.data_bit,(inside B).stay]
  · change (r (C.atPt x y z, link 1)).1 ∈ C.insideSet ∧ Linked r _ (C.atPt x y z,link 1)
    cases x using Fin.lastCases with
    | last => exact (hp (mem_image_of_mem C.sidePort (mem_univ (0,y,z)))).elim
    | cast x =>
      rw [Linked,C.east]
      refine ⟨⟨x.succ,y,z,rfl⟩,?_⟩
      simp only [mark,OpenRouting.src,OpenRouting.dst,C.data_bit,(inside B).east]
  · change (r (C.atPt x y z, link 2)).1 ∈ C.insideSet ∧ Linked r _ (C.atPt x y z,link 2)
    cases y using Fin.lastCases with
    | last => exact (hp (mem_image_of_mem C.sidePort (mem_univ (1,x,z)))).elim
    | cast y =>
      rw [Linked,C.north]
      refine ⟨⟨x,y.succ,z,rfl⟩,?_⟩
      simp only [mark,OpenRouting.src,OpenRouting.dst,C.data_bit,(inside B).north]
  · change (r (C.atPt x y z, link 3)).1 ∈ C.insideSet ∧ Linked r _ (C.atPt x y z,link 3)
    cases z using Fin.lastCases with
    | last => exact (hp (mem_image_of_mem C.sidePort (mem_univ (2,x,y)))).elim
    | cast z =>
      rw [Linked,C.up]
      refine ⟨⟨x,y,z.succ,rfl⟩,?_⟩
      simp only [mark,OpenRouting.src,OpenRouting.dst,C.data_bit,(inside B).up]

end Chart

end
end DiamondDimerizationEntropy.CubicWindow
