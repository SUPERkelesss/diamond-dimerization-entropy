module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismRows.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismPacking

/-! Real-valued port rows in raw coordinates. This interface keeps
the incoming and outgoing face values separate at a free boundary. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Grid3 OpenRouting Finset SurfaceBlocks
open GridIce (diamond Bond restrictFlow)
open PairGraph (domain Tilt FeasibleBlock feasible_iff)
open OpenRouting.Packing (wire)
noncomputable section

abbrev Rows := ℕ → Raw → Bool → Tilt

def bottom (A : Rows) (p : Raw) := A 0 p true 3 - 1/4

structure Valid (σ : ℕ → Bool) (H W : ℕ) (A : Rows) : Prop where
  ok : ∀ k < H, ∀ p ∈ square W, ∀ b, A k p b ∈ domain
  hor : ∀ k < H, ∀ p ∈ square W, ∀ j : Fin 3, p+hop (σ k) j ∈ square W →
    A k p false j.castSucc = A k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k, k+1 < H → ∀ p ∈ square W, A k p false 3 = A (k+1) p true 3

structure Supported (σ : ℕ → Bool) (H W : ℕ) (A : Rows) : Prop where
  ok : ∀ k p b, A k p b ∈ domain
  hor : ∀ k p (j : Fin 3), A k p false j.castSucc = A k (p+hop (σ k) j) true j.castSucc
  ver : ∀ k p, A k p false 3 = A (k+1) p true 3
  outside : ∀ k p, (k,p) ∉ box H W → ∀ b j, A k p b j = 1/4

variable {d R T : ℕ} {σ : ℕ → Bool}

theorem endpoint (e : Bond diamond (cube 0 d)) :
    ∃ x : Tile d, ∃ s : Bool, wire x s e.val.2 = e := by
  rcases (GridIce.mem_edges _ _ _).mp e.property with a|a
  · exact ⟨⟨_,a⟩,false,rfl⟩
  refine ⟨⟨_,a⟩,true,Subtype.ext ?_⟩
  change (GridIce.src diamond e.val.2 (GridIce.dst diamond e.val.2 e.val.1),e.val.2) = e.val
  rw [GridIce.src_dst]

theorem feasible_rows (F : Field d) :
    FeasibleBlock F ↔ ∀ x : Tile d, ∀ b, (fun j => F (wire x b j)) ∈ domain := by
  let G := fun e : GridIce.Wire => if h : e ∈ GridIce.edges diamond (cube 0 d) then F ⟨e,h⟩ else 0
  have e : restrictFlow diamond (cube 0 d) G = F := by
    funext a; simp only [restrictFlow,G,dite_eq_left a.property]
  rw [← e,feasible_iff]
  constructor
  · intro h x b
    refine ⟨fun j => h.1 _ (wire x b j).property,?_⟩
    cases b
    · exact (h.2 x.val x.property).1
    · exact (h.2 x.val x.property).2
  intro h
  constructor
  · intro a ha
    obtain ⟨x,b,q⟩ := endpoint (d := d) ⟨a,ha⟩
    have k := (h x b).1 a.2
    dsimp only at k
    rw [show wire x b a.2 = ⟨a,ha⟩ from q] at k
    exact k
  exact fun a ha => ⟨(h ⟨a,ha⟩ false).2,(h ⟨a,ha⟩ true).2⟩


end
end DiamondDimerizationEntropy.Prism
