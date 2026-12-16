module

public import DiamondDimerizationEntropy.OpenSplit

/-!
A closed filling records both endpoints, but has exactly one independent
bit per edge. This identification preserves the labelled matching count.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open ClosedIce Finset PairGraph
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N] (e : Routing N)

abbrev Full (e : Routing N) := Filling e univ

def bondMark (x : Full e) (p : Slot N) := mark x.val (src p)

omit [Fintype N] [DecidableEq N] in
theorem row_one (x : ColorVertex.Ports) :
    (univ.filter fun i => x i).card = 1 ↔ total x = 1 := by
  have h : ∀ v : ColorVertex.Ports, (univ.filter fun i => v i).card = 1 ↔
      total v = 1 := by decide +kernel
  exact h x

omit [DecidableEq N] in
theorem at_target (x : Full e) (p : Slot N) :
    mark x.val (dst p) = bondMark e x (e.symm p) := by
  have l := x.property.2 (e.symm p) (mem_univ _)
  rw [Linked,Equiv.apply_symm_apply] at l
  exact l.symm

theorem bond_legal (x : Full e) : (network e).Perfect (bondMark e x) := by
  rw [perfect_iff]
  refine ⟨fun v => (row_one _).mpr (x.property.1 (v,false)),fun u => ?_⟩
  simp_rw [← at_target]
  exact (row_one _).mpr (x.property.1 (u,true))

def fromEdges (y : Slot N → Bool) : State N :=
  fun v i => if v.2 then y (e.symm (v.1,i)) else y (v.1,i)

theorem from_legal (y : Slot N → Bool) (h : (network e).Perfect y) :
    Legal e univ (fromEdges e y) := by
  rw [perfect_iff] at h
  refine ⟨?_,fun p _ => ?_⟩
  · rintro ⟨v,_|_⟩
    · exact (row_one _).mp (h.1 v)
    · exact (row_one _).mp (h.2 v)
  change y p = y (e.symm (e p))
  rw [Equiv.symm_apply_apply]

omit [DecidableEq N] in
theorem recover (x : Full e) : fromEdges e (bondMark e x) = x.val := by
  funext v i
  rcases v with ⟨v,_|_⟩
  · rfl
  exact (at_target e x (v,i)).symm

theorem card_full : Fintype.card (Full e) = (network e).count := by
  classical
  rw [← card_univ,Network.count]
  refine card_bij (fun x _ => bondMark e x)
    (fun x _ => mem_filter.mpr ⟨mem_univ _,bond_legal e x⟩) ?_ ?_
  · intro x _ y _ h
    apply Subtype.ext
    rw [← recover e x,← recover e y,h]
  exact fun y hy => ⟨⟨fromEdges e y,from_legal e y (mem_filter.mp hy).2⟩,mem_univ _,rfl⟩

variable {e}

def forget {s t : Finset (Slot N)} (h : t ⊆ s) (x : Filling e s) : Filling e t :=
  ⟨x.val,x.property.1,fun p hp => x.property.2 p (h hp)⟩

omit [Fintype N] [DecidableEq N] in
theorem forget_inj {s t : Finset (Slot N)} (h : t ⊆ s) :
    Function.Injective (forget (e := e) h) :=
  fun _ _ f => Subtype.ext (congrArg (fun z : Filling e t => z.val) f)

end
end DiamondDimerizationEntropy.OpenRouting
