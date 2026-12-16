module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairBoard.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridLaw
public import DiamondDimerizationEntropy.PairPort

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section
variable (σ : Stack) (D : Finset Cell)

abbrev Node := Cell × Bool
abbrev Bits := Wire → Bool
abbrev Labels := Node → Fin 3
abbrev Double := Wire → Fin 3

def socket (v : Node) (i : Fin 4) : Wire :=
  (if v.2 then src σ i v.1 else v.1,i)

def endAt (t : Bool) (e : Wire) : Node :=
  (if t then dst σ e.2 e.1 else e.1,t)

@[simp] theorem end_socket (v : Node) (i : Fin 4) :
    endAt σ v.2 (socket σ v i) = v := by
  rcases v with ⟨v,_|_⟩ <;> simp [socket,endAt]

@[simp] theorem socket_end (t : Bool) (e : Wire) :
    socket σ (endAt σ t e) e.2 = e := by
  cases t <;> simp [socket,endAt]

@[simp] theorem socket_snd (v : Node) (i : Fin 4) : (socket σ v i).2 = i := rfl
@[simp] theorem end_snd (t : Bool) (e : Wire) : (endAt σ t e).2 = t := rfl

def nodes := D ×ˢ (univ : Finset Bool)
@[simp] theorem mem_nodes (v : Node) : v ∈ nodes D ↔ v.1 ∈ D := by simp [nodes]

theorem socket_mem {v : Node} (hv : v ∈ nodes D) (i : Fin 4) : socket σ v i ∈ edges σ D := by
  rcases v with ⟨v,_|_⟩ <;> simp [socket,mem_edges] at hv ⊢
  · exact Or.inl hv
  · exact Or.inr hv

def row {α : Type} (X : Wire → α) (v : Node) : Fin 4 → α := X ∘ socket σ v

def Legal (X : Bits) : Prop := ∀ v ∈ nodes D, total (row σ X v) = 1

def Sample (X : Bits) : Prop := Legal σ D X ∧ ∀ e ∉ edges σ D, X e = false

structure Pair where
  x : Bits
  y : Bits
  d : Labels

def Labelled (X Y : Bits) (d : Labels) : Prop :=
  (∀ v ∈ nodes D, compatible (row σ X v) (row σ Y v) (d v)) ∧
    ∀ v ∉ nodes D, d v = 0

structure Good (z : Pair) : Prop where
  first : Sample σ D z.x
  second : Sample σ D z.y
  labels : Labelled σ D z.x z.y z.d

def flow (X : Bits) (e : Wire) : ℝ := (X e).toNat

theorem legal_iff (X : Bits) : Legal σ D X ↔ Law σ D 1 (flow X) := by
  have h (v : Node) : total (row σ X v) = 1 ↔
      ∑ i, flow X (socket σ v i) = 1 := by
    unfold flow total row
    simp only [Function.comp_apply]
    norm_cast
  constructor
  · intro g x hx
    exact ⟨(h (x,false)).mp (g _ ((mem_nodes D _).mpr hx)),
      (h (x,true)).mp (g _ ((mem_nodes D _).mpr hx))⟩
  rintro g ⟨x,_|_⟩ hx
  · exact (h (x,false)).mpr (g _ ((mem_nodes D _).mp hx)).1
  · exact (h (x,true)).mpr (g _ ((mem_nodes D _).mp hx)).2
end

end DiamondDimerizationEntropy.PairGraph
