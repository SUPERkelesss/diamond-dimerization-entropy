module

public import DiamondDimerizationEntropy.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.SetTheory.Cardinal.Finite

/-! Relate the labelled, four-slot counts used in transfer matrices to
the standard perfect-matching predicate on a simple graph. -/

@[expose] public section
namespace DiamondDimerizationEntropy
open Finset
noncomputable section

variable {V E : Type*}

/-- The number D(G) of perfect matchings of a finite simple graph. -/
def D (G : SimpleGraph V) : ℕ := Nat.card {M : G.Subgraph // M.IsPerfectMatching}

namespace Network
variable (G : Network V E)

def Joins (e : E) (u v : V) : Prop := G.ends e = (u,v) ∨ G.ends e = (v,u)

def Simple : Prop := ∀ ⦃e f : E⦄ ⦃u v : V⦄, G.Joins e u v → G.Joins f u v → e = f

def graph : SimpleGraph V where
  Adj u v := ∃ e, G.Joins e u v
  symm := ⟨fun _ _ ⟨e,h⟩ => ⟨e,Or.symm h⟩⟩
  loopless := by
    constructor
    rintro v ⟨e,h⟩
    have p := G.no_loop e
    rw [Or.elim h id id] at p
    exact p rfl

def chosen (x : E → Bool) : G.graph.Subgraph where
  verts := Set.univ
  Adj u v := ∃ e, x e = true ∧ G.Joins e u v
  adj_sub := fun ⟨e,_,h⟩ => ⟨e,h⟩
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ ⟨e,h,j⟩ => ⟨e,h,Or.symm j⟩⟩

theorem other_end {e : E} {u v w : V} (h : G.Joins e u v) (j : G.Joins e u w) :
    v = w := by
  rcases h with h|h <;> rcases j with j|j <;>
    have l := h.symm.trans j <;> simp only [Prod.mk.injEq] at l <;> exact (by grind)

theorem incident_iff {e : E} {v : V} :
    ((G.ends e).1 = v ∨ (G.ends e).2 = v) ↔ ∃ w, G.Joins e v w := by
  constructor
  · rintro (rfl|rfl)
    · exact ⟨(G.ends e).2,Or.inl rfl⟩
    exact ⟨(G.ends e).1,Or.inr rfl⟩
  rintro ⟨w,h|h⟩
  · exact Or.inl (congrArg Prod.fst h)
  exact Or.inr (congrArg Prod.snd h)

section
variable [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem perfect_edges (x : E → Bool) :
    G.Perfect x ↔ ∀ v, ∃! e, x e = true ∧ ∃ w, G.Joins e v w := by
  unfold Perfect
  apply forall_congr'
  intro v
  rw [card_eq_one]
  constructor
  · rintro ⟨e,h⟩
    have e' (i : E) : (x i = true ∧ ∃ w, G.Joins i v w) ↔ i = e := by
      have r := Finset.ext_iff.mp h i
      simpa only [mem_filter,mem_univ,true_and,mem_singleton,incident_iff] using r
    exact ⟨e,(e' e).mpr rfl,fun i h => (e' i).mp h⟩
  rintro ⟨e,h,u⟩
  refine ⟨e,?_⟩
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_singleton,incident_iff]
  exact ⟨u i,by rintro rfl; exact h⟩

omit [DecidableEq E] in
theorem perfect_chosen (h : G.Simple) (x : E → Bool) :
    (G.chosen x).IsPerfectMatching ↔ G.Perfect x := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff,perfect_edges]
  apply forall_congr'
  intro v
  constructor
  · rintro ⟨w,⟨e,he,j⟩,u⟩
    refine ⟨e,⟨he,w,j⟩,?_⟩
    rintro z ⟨b,y,c⟩
    have eq := u y ⟨z,b,c⟩
    subst y
    exact h c j
  rintro ⟨e,⟨he,w,j⟩,u⟩
  refine ⟨w,⟨e,he,j⟩,?_⟩
  rintro y ⟨z,b,c⟩
  have eq := u z ⟨b,y,c⟩
  subst z
  exact G.other_end c j

end

def mark (M : G.graph.Subgraph) (e : E) : Bool := by
  classical
  exact decide (M.Adj (G.ends e).1 (G.ends e).2)

theorem mark_iff (M : G.graph.Subgraph) (e : E) :
    G.mark M e = true ↔ M.Adj (G.ends e).1 (G.ends e).2 := by
  classical
  simp only [mark,decide_eq_true_eq]

theorem mark_chosen (h : G.Simple) (x : E → Bool) : G.mark (G.chosen x) = x := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [mark_iff]
  constructor
  · rintro ⟨i,b,j⟩
    rwa [← h j (show G.Joins e _ _ from Or.inl rfl)]
  exact fun b => ⟨e,b,Or.inl rfl⟩

theorem chosen_mark (M : G.graph.Subgraph) (h : M.IsSpanning) : G.chosen (G.mark M) = M := by
  apply SimpleGraph.Subgraph.ext
  · exact Set.ext fun v => ⟨fun _ => h v,fun _ => Set.mem_univ _⟩
  funext u v
  apply propext
  constructor
  · rintro ⟨e,b,j⟩
    have a := (G.mark_iff M e).mp b
    rcases j with j|j <;> rw [j] at a
    · exact a
    exact M.adj_symm a
  intro m
  obtain ⟨e,j⟩ := M.adj_sub m
  refine ⟨e,(G.mark_iff M e).mpr ?_,j⟩
  rcases j with j|j <;> rw [j]
  · exact m
  exact M.adj_symm m

section
variable [Fintype E] [DecidableEq V] [DecidableEq E]

def matchingEquiv (h : G.Simple) :
    {x : E → Bool // G.Perfect x} ≃ {M : G.graph.Subgraph // M.IsPerfectMatching} where
  toFun x := ⟨G.chosen x.val,(G.perfect_chosen h _).mpr x.property⟩
  invFun M := ⟨G.mark M.val,(G.perfect_chosen h _).mp
    (by rw [G.chosen_mark _ M.property.2]; exact M.property)⟩
  left_inv x := Subtype.ext (G.mark_chosen h _)
  right_inv M := Subtype.ext (G.chosen_mark _ M.property.2)

theorem count_graph (h : G.Simple) : D G.graph = G.count := by
  classical
  rw [D,← Nat.card_congr (G.matchingEquiv h),Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

end
end Network
end
end DiamondDimerizationEntropy
