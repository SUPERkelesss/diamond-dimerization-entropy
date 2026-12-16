module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenSheets.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenRouting
public import DiamondDimerizationEntropy.Layers

/-! Reading a vertical path in a stack with part of its closing
seam removed. The two masks are both retained in the same sample. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenSheets
open Finset Layers OpenRouting FourierVertex
open PairGraph (total)
noncomputable section

abbrev Site (n : ℕ) (Q : Type) := Fin (n+1) × Q
abbrev Walk (n : ℕ) (Q : Type) :=
  Mask Q × Mask Q × (Fin n → Mask Q) × (Fin (n+1) → Labels Q)

variable {Q : Type} {n : ℕ} (d : Fin (n+1) → Offsets Q)

def graph := route (finRotate (n+1)) d
def bottom (x : Walk n Q) : Fin (n+1) → Mask Q := Fin.cons x.1 x.2.2.1
def top (x : Walk n Q) : Fin (n+1) → Mask Q := Fin.snoc x.2.2.1 x.2.1

def make (x : Walk n Q) : State (Site n Q) := fun a =>
  let i := a.1.1
  if a.2 then bundle (bottom x i) (cross (d i) (x.2.2.2 i)) a.1.2
  else bundle (top x i) (x.2.2.2 i) a.1.2

def parse (z : State (Site n Q)) : Walk n Q :=
  (fun p => z ((0,p),true) 0, fun p => z ((Fin.last n,p),false) 0,
    fun i p => z ((i.castSucc,p),false) 0,
    fun i p j => z ((i,p),false) j.succ)

def first (z : State (Site n Q)) : Mask Q := (parse z).1
def last (z : State (Site n Q)) : Mask Q := (parse z).2.1

@[simp] theorem parse_make (x : Walk n Q) : parse (make d x) = x := by
  simp [parse,make,bottom,top]

@[simp] theorem first_make (x : Walk n Q) : first (make d x) = x.1 := by
  rw [first,parse_make]
@[simp] theorem last_make (x : Walk n Q) : last (make d x) = x.2.1 := by
  rw [last,parse_make]

theorem successor (i : Fin n) (p : Q) :
    graph d ((i.castSucc,p),0) = ((i.succ,p),0) := by
  simp [graph,route]

theorem close (p : Q) :
    graph d ((Fin.last n,p),0) = ((0,p),0) := by
  simp [graph,route]

theorem across (i : Fin (n+1)) (p : Q) (j : Fin 3) :
    graph d ((i,p),j.succ) = ((i,d i j p),j.succ) := by
  simp [graph,route]

variable [Fintype Q] [DecidableEq Q]

def wired (n : ℕ) (T : Finset Q) : Finset (Slot (Site n Q)) :=
  univ.filter fun k => ¬(k.2 = 0 ∧ k.1.1 = Fin.last n ∧ k.1.2 ∈ T)

@[simp] theorem ordinary (i : Fin n) (p : Q) (T : Finset Q) :
    ((i.castSucc,p),0) ∈ wired n T := by
  have ne : i.castSucc ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [wired,ne]

@[simp] theorem horizontal (i : Fin (n+1)) (p : Q) (j : Fin 3) (T : Finset Q) :
    ((i,p),j.succ) ∈ wired n T := by simp [wired]

@[simp] theorem closing (p : Q) (T : Finset Q) :
    ((Fin.last n,p),0) ∈ wired n T ↔ p ∉ T := by simp [wired]

theorem makes (T : Finset Q) (x : Walk n Q) :
    (∀ p ∈ wired n T, Linked (graph d) (make d x) p) ↔
      ∀ p ∉ T, x.1 p = x.2.1 p := by
  constructor
  · intro h p hp
    have k := h _ ((closing p T).mpr hp : ((Fin.last n,p),0) ∈ wired n T)
    rw [Linked,close] at k
    simpa [src,dst,mark,make,bottom,top] using k.symm
  rintro h ⟨⟨i,p⟩,j⟩ hj
  unfold Linked
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.lastCases with
    | last =>
      rw [close]
      simpa [src,dst,mark,make,bottom,top] using (h p ((closing _ _).mp hj)).symm
    | cast i =>
      rw [successor]
      simp [src,dst,mark,make,bottom,top]
  | succ j =>
    rw [across]
    simp [src,dst,mark,make,cross]

theorem make_parse {T : Finset Q} (z : Filling (graph d) (wired n T)) :
    make d (parse z.val) = z.val := by
  funext a j
  rcases a with ⟨⟨i,p⟩,s⟩
  cases s
  · cases j using Fin.cases with
    | zero => cases i using Fin.lastCases <;> simp [make,parse,top]
    | succ j => simp [make,parse]
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases with
    | zero => simp [make,bottom,parse]
    | succ i =>
      have h := z.property.2 _ (ordinary i p T)
      rw [Linked,successor] at h
      simpa [make,bottom,parse,mark,src,dst] using h
  | succ j =>
    have h := z.property.2 _ (horizontal i ((d i j).symm p) j T)
    rw [Linked,across,Equiv.apply_symm_apply] at h
    simpa [make,cross,parse,mark,src,dst] using h

end
end DiamondDimerizationEntropy.OpenSheets
