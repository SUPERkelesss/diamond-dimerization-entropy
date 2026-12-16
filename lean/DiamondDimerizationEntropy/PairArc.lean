module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairArc.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairBoard
public import DiamondDimerizationEntropy.PairSplit
public import DiamondDimerizationEntropy.PairKeep
public import DiamondDimerizationEntropy.PairColor

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section
variable (σ : Stack) (D : Finset Cell)

def Routing (q : Double) (d : Labels) : Prop :=
  (∀ v ∈ nodes D, valid (lit (row σ q v)) (d v)) ∧ ∀ v ∉ nodes D, d v = 0

def arc (q : Double) (d : Labels) (t : Bool) (e : Wire) : Wire :=
  let v := endAt σ t e
  if v ∈ nodes D then socket σ v (mate (lit (row σ q v)) (d v) e.2) else e

variable {q : Double} {d : Labels}

theorem arc_socket {v : Node} (hv : v ∈ nodes D) (i : Fin 4) :
    arc σ D q d v.2 (socket σ v i) =
      socket σ v (mate (lit (row σ q v)) (d v) i) := by
  simp [arc,hv]

theorem arc_end (t : Bool) (e : Wire) :
    endAt σ t (arc σ D q d t e) = endAt σ t e := by
  simp only [arc]
  split
  · exact end_socket σ (endAt σ t e) _
  rfl

theorem Routing.inv (g : Routing σ D q d) (t : Bool) :
    Function.Involutive (arc σ D q d t) := by
  intro e
  by_cases hv : endAt σ t e ∈ nodes D
  · have w := (valid_mate (g.1 _ hv)).1 e.2
    unfold arc
    simp only [ite_true,hv,show endAt σ t (socket σ (endAt σ t e)
      (mate (lit (row σ q (endAt σ t e))) (d (endAt σ t e)) e.2)) = endAt σ t e
        from end_socket σ (endAt σ t e) _,socket_snd,w,socket_end]
  simp [arc,hv]

theorem Routing.moves (g : Routing σ D q d) (t : Bool) (e : Wire) :
    arc σ D q d t e ≠ e ↔ endAt σ t e ∈ nodes D ∧ q e = 1 := by
  by_cases hv : endAt σ t e ∈ nodes D
  · have h := (valid_mate (g.1 _ hv)).2 e.2
    simp only [lit,row,Function.comp_apply,socket_end,decide_eq_true_eq] at h
    simp only [arc,hv,ite_true,true_and,← h]
    constructor
    · exact fun ne eq => ne (by unfold row; rw [eq,socket_end])
    exact fun ne eq => ne (congrArg Prod.snd eq)
  simp [arc,hv]

def Painted (q : Double) (d : Labels) (X : Bits) :=
  Paint (arc σ D q d false) (arc σ D q d true) X

theorem paint_iff (g : Routing σ D q d) (X : Bits) :
    Painted σ D q d X ↔ ∀ v ∈ nodes D, ∀ i, lit (row σ q v) i = true →
      row σ X v (mate (lit (row σ q v)) (d v) i) ≠ row σ X v i := by
  constructor
  · intro P v hv i h
    have m : arc σ D q d v.2 (socket σ v i) ≠ socket σ v i :=
      (g.moves σ D _ _).mpr ⟨by simpa using hv,of_decide_eq_true h⟩
    have u : ∀ t e, arc σ D q d t e ≠ e → X (arc σ D q d t e) ≠ X e := by
      rintro (_|_)
      · exact P.1
      exact P.2
    have a := u _ _ m
    rw [arc_socket σ D hv] at a
    exact a
  intro P
  have go (t : Bool) (e : Wire) (ne : arc σ D q d t e ≠ e) :
      X (arc σ D q d t e) ≠ X e := by
    obtain ⟨v,h⟩ := (g.moves σ D t e).mp ne
    have a := P _ v e.2 (by simp [lit,row,h])
    simp only [row,Function.comp_apply,socket_end] at a
    simpa only [arc,v,ite_true,row] using a
  exact ⟨go false,go true⟩

theorem Routing.paint (g : Routing σ D q d) : ∃ X, Painted σ D q d X :=
  color _ _ (g.inv σ D false) (g.inv σ D true)
end

end DiamondDimerizationEntropy.PairGraph
