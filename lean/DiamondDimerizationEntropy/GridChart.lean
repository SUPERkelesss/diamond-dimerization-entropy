module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridChart.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube
public import DiamondDimerizationEntropy.FlowDensity
public import DiamondDimerizationEntropy.FlowLocal

/-! A chart consists of two vertices at each cell. Adjacency of cells
is unoriented, accommodating arbitrary layer signs. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

open FlowHall

def packet (w : Cell → Bool → V) (D : Finset Cell) :=
  D.biUnion (fun x => ({w x false,w x true} : Finset V))

def defect (π : V → Cell) (E' : Finset E) := E'.image (π ∘ l) ∪ E'.image (π ∘ r)

def linked (a b : V) : Prop := ∃ e, l e = a ∧ r e = b ∨ l e = b ∧ r e = a

structure Chart (w : Cell → Bool → V) (π : V → Cell) (D : Finset Cell) : Prop where
  loc : ∀ x ∈ D, ∀ i, π (w x i) = x
  withinCell : ∀ x ∈ D, linked l r (w x false) (w x true)
  across : ∀ d ∈ ({e1,e2,e3}:Finset Cell), ∀ x ∈ D, x+d ∈ D →
    ∃ i j, linked l r (w x i) (w (x+d) j)
  degree : ∀ v ∈ packet w D, (touch l r {v}).card ≤ 4
  neighbor : ∀ x ∈ D, ∀ i v, linked l r (w x i) v → ∃ y ∈ cube x 1, ∃ j, v = w y j

variable {π : V → Cell} {w : Cell → Bool → V} {D : Finset Cell}

omit [Fintype V] [Fintype E] [DecidableEq E] in
@[simp] theorem mem_packet {v : V} : v ∈ packet w D ↔ ∃ x ∈ D, ∃ i, v = w x i := by
  simp [packet,Bool.exists_bool]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem packet_mono {T : Finset Cell} (h : D ⊆ T) :
    packet w D ⊆ packet w T := by
  intro v hv
  obtain ⟨x,hx,e⟩ := mem_packet.mp hv
  exact mem_packet.mpr ⟨x,h hx,e⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem defect_card (π : V → Cell) (A : Finset E) :
    (defect l r π A).card ≤ 2*A.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end

end DiamondDimerizationEntropy.Grid3
