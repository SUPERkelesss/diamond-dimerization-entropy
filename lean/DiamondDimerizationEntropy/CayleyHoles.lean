module

public import DiamondDimerizationEntropy.CayleyMask
@[expose] public section
namespace DiamondDimerizationEntropy.CayleyCut
open OpenRouting Rewire ClosedIce Finset Dimer
open scoped Classical
noncomputable section
variable {N : Type} [Fintype N] [DecidableEq N] [AddCommGroup N]
    {r : Routing N} {v : Fin 4 → N} {S : Finset (Slot N)}

def left (x : Loose r S) := S.filter fun p => x.val (p.1,false) p.2
def right (x : Loose r S) := S.filter fun p => x.val ((r p).1,true) (r p).2
def keep (v : Fin 4 → N) (x : Loose r S) : Mask N := fun i j =>
  ∃ k, j = i + v k ∧ (i,k) ∉ S ∧ x.val (i,false) k = true

theorem keep_sub (x : Loose r S) (i j : N) (h : keep v x i j) : G v i j := by
  obtain ⟨k,e,_⟩ := h
  exact (adjacent i j).mpr ⟨k,e⟩

theorem Simple.toV (h : Simple r v) (x : Loose r S) (i : N) (k : Fin 4) :
    keep v x i (i+v k) ↔ (i,k) ∉ S ∧ x.val (i,false) k = true := by
  refine ⟨?_,fun a => ⟨k,rfl,a⟩⟩
  rintro ⟨j,e,b⟩
  exact h.distinct (add_left_cancel e) ▸ b

theorem Simple.toU (h : Simple r v) (x : Loose r S) (j : N) (k : Fin 4) :
    keep v x (j-v k) j ↔ (j-v k,k) ∉ S ∧ x.val (j,true) k = true := by
  have a := h.toV x (j-v k) k
  rw [sub_add_cancel] at a
  rw [a]
  refine and_congr_right fun b => ?_
  have g := x.property.2 (j-v k,k) (mem_compl.mpr b)
  rw [Linked,h.route,sub_add_cancel] at g
  exact iff_of_eq (congrArg (· = true) g)

theorem degree {w : ColorVertex.Ports} (ok : PairGraph.total w = 1)
    (C Q : Fin 4 → Prop) [DecidablePred Q] {b : Prop} [Decidable b]
    (eq : ∀ k, Q k ↔ ¬C k ∧ w k = true)
    (stub : b ↔ ∃ k, C k ∧ w k = true) :
    (∑ k, if Q k then 1 else (0:ℕ)) = if b then 0 else 1 := by
  obtain ⟨u,hu⟩ := card_eq_one.mp ((row_one w).mpr ok)
  have one (k) : w k = true ↔ k = u := by
    have t := congrArg (k ∈ ·) hu
    simpa using t
  have bb : b ↔ C u := by simp [stub,one]
  rw [sum_eq_single u]
  · rw [if_congr (eq u) rfl rfl,if_congr bb rfl rfl]
    simp [one]
  · exact fun k _ hk => ite_eq_right fun a => hk ((one k).mp ((eq _).mp a).2)
  exact fun e => (e (mem_univ _)).elim

private theorem redetermine (b : Prop) (d : Decidable b) [d' : Decidable b] :
    @ite ℕ b d 0 1 = if b then 0 else 1 := by rw [Subsingleton.elim d d']

theorem Simple.legal (h : Simple r v) (x : Loose r S) :
    Dimer.Legal (G v) (keep v x) ((left x).image Prod.fst) ((right x).image (fun p => (r p).1)) := by
  refine ⟨keep_sub x,?_,?_⟩
  · intro i
    rw [h.by_row (keep_sub x),redetermine (i ∈ (left x).image Prod.fst)]
    refine @degree _ (x.property.1 (i,false)) (fun k => (i,k) ∈ S) _ _ _ _ (h.toV x i) ?_
    constructor
    · intro a
      obtain ⟨⟨j,k⟩,f,e⟩ := mem_image.mp a
      change j = i at e
      subst j; exact ⟨k,mem_filter.mp f⟩
    rintro ⟨k,a⟩
    exact mem_image.mpr ⟨(i,k),mem_filter.mpr a,rfl⟩
  intro j
  rw [h.by_col (keep_sub x),redetermine (j ∈ (right x).image (fun p => (r p).1))]
  refine @degree _ (x.property.1 (j,true)) (fun k => (j-v k,k) ∈ S) _ _ _ _ (h.toU x j) ?_
  constructor
  · intro a
    obtain ⟨⟨i,k⟩,f,e⟩ := mem_image.mp a
    change (r (i,k)).1 = j at e
    rw [h.route] at e
    change i+v k = j at e
    subst j
    obtain ⟨g,u⟩ := mem_filter.mp f
    rw [h.route] at u
    exact ⟨k,by rw [add_sub_cancel_right]; exact g,u⟩
  rintro ⟨k,g,u⟩
  exact mem_image.mpr ⟨(j-v k,k),mem_filter.mpr ⟨g,by rw [h.route,sub_add_cancel]; exact u⟩,
    by rw [h.route,sub_add_cancel]⟩

end
end DiamondDimerizationEntropy.CayleyCut
