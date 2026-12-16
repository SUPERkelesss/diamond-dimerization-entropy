module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenRouting.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaSupport
public import DiamondDimerizationEntropy.PairPort

/-! Partial wiring of an arbitrary bipartite four-regular port graph.
A mark means occupancy. The replica calculation uses incoming arrows,
so marks at V are complemented in the observable. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open ColorVertex ClosedIce FourierVertex Replica Finset
open PairGraph (total)
noncomputable section

abbrev Slot (N : Type) := N × Fin 4
abbrev Port (N : Type) := (N × Bool) × Fin 4
abbrev State (N : Type) := N × Bool → Ports

variable {N : Type}

def src (p : Slot N) : Port N := ((p.1,false),p.2)
def dst (p : Slot N) : Port N := ((p.1,true),p.2)
def mark (x : State N) (k : Port N) : Bool := x k.1 k.2

def incoming (x : State N) (k : Port N) : Bool :=
  if k.1.2 then mark x k else !(mark x k)

def Balanced (x : State N) := ∀ a, total (x a) = 1

def Linked (r : Routing N) (x : State N) (p : Slot N) :=
  mark x (src p) = mark x (dst (r p))

def Legal (r : Routing N) (w : Finset (Slot N)) (x : State N) :=
  Balanced x ∧ ∀ p ∈ w, Linked r x p

abbrev Filling (r : Routing N) (w : Finset (Slot N)) := {x // Legal r w x}

def orient : Equiv.Perm (State N) where
  toFun x v i := incoming x (v,i)
  invFun x v i := incoming x (v,i)
  left_inv := by intro x; funext v i; cases h : v.2 <;> simp [incoming,mark,h]
  right_inv := by intro x; funext v i; cases h : v.2 <;> simp [incoming,mark,h]

theorem routing_matching (r : Routing N) [Fintype N] (w : Finset (Slot N)) :
    Matching src (dst ∘ r) univ w := by
  have si : Function.Injective (src (N := N)) := by
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp [src]
  have di : Function.Injective (dst (N := N)) := by
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp [dst]
  exact ⟨fun _ _ => mem_univ _,fun _ _ => mem_univ _,si.injOn,
    (di.comp r.injective).injOn,fun _ _ _ _ h => Bool.false_ne_true
      (congrArg (fun p : Port N => p.1.2) h)⟩

variable [Fintype N] [DecidableEq N]

instance fillingDecidable (r : Routing N) (w : Finset (Slot N)) (x : State N) :
    Decidable (Legal r w x) := by
  unfold Legal Balanced Linked
  infer_instance

omit [DecidableEq N] in
theorem ice_weight (x : State N) :
    vertexWeight Prod.snd (orient x) = if ∀ v, total (x v) = 1 then 1 else 0 := by
  have e (v : N × Bool) :
      (univ.filter fun i => orient x v i).card = demand v.2 ↔ total (x v) = 1 := by
    have h : ∀ (y : Ports) (s : Bool),
        (univ.filter fun i => if s then y i else !(y i)).card = demand s ↔ total y = 1 := by
      decide +kernel
    exact h (x v) v.2
  simp only [vertexWeight, single,e,Fintype.prod_ite_zero,prod_const_one]

theorem linked_weight (r : Routing N) (w : Finset (Slot N)) (x : State N) :
    gate incoming src (dst ∘ r) w x =
      if ∀ p ∈ w, mark x (src p) = mark x (dst (r p)) then 1 else 0 := by
  have e (p : Slot N) : cross (incoming x (src p)) (incoming x ((dst ∘ r) p)) =
      if mark x (src p) = mark x (dst (r p)) then 1 else 0 := by
    change cross (!(mark x (src p))) (mark x (dst (r p))) = _
    cases mark x (src p) <;> cases mark x (dst (r p)) <;> simp [cross]
  simp only [gate,e,prod_ite_zero,prod_const_one]

theorem positive (r : Routing N) (w : Finset (Slot N)) {s : Finset (Port N)}
    (free : ∀ p ∈ w, src p ∉ s ∧ dst (r p) ∉ s) :
    Positive (fun x : Filling r w => incoming x.val) (fun _ => 1) s := by
  have p : Positive incoming (fun x : State N => vertexWeight Prod.snd (orient x)) univ :=
    (independent Prod.snd).pull orient
  apply ((routing_matching r w).connect p (subset_univ s) free).support
  intro x
  rw [ice_weight,linked_weight]
  unfold Legal Balanced Linked
  split_ifs <;> simp_all

end
end DiamondDimerizationEntropy.OpenRouting
