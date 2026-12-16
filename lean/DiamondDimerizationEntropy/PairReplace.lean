module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairReplace.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairPaint

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section
variable (σ : Stack) (D : Finset Cell)

def SameFar (o : Cell) (m : ℕ) (z z' : Pair) :=
  (∀ e : Wire, e.1 ∉ cube o m → z.level e = z'.level e) ∧
  (∀ v : Node, v.1 ∉ cube o m → z.d v = z'.d v)

def Retained (o : Cell) (m : ℕ) (z z' : Pair) :=
  Keeps (arc σ D z.level z.d false) (arc σ D z.level z.d true)
    {e | e.1 ∈ cube o m} z.x z'.x

theorem socket_near (v : Node) (i : Fin 4) : (socket σ v i).1 ∈ cube v.1 1 := by
  cases v with
  | mk x t =>
    cases t
    · simp [socket,mem_cube]
    exact src_mem σ i x

theorem end_near (t : Bool) (e : Wire) : (endAt σ t e).1 ∈ cube e.1 1 := by
  cases t
  · simp [endAt,mem_cube]
  exact dst_mem σ _ _

variable {m : ℕ} {o : Cell} {z : Pair} {q : Double}

theorem row_far (same : ∀ e : Wire, e.1 ∉ cube o m → z.level e = q e)
    (v : Node) (hv : v.1 ∉ cube o (m+1)) :
    row σ z.level v = row σ q v := by
  funext i
  apply same
  intro a
  exact hv (cube_step a (symm_mem_cube (socket_near σ v i)))

theorem replace (h : Good σ D z) (b : Balanced σ D q)
    (same : ∀ e : Wire, e.1 ∉ cube o m → z.level e = q e) :
    ∃ w, Good σ D w ∧ w.level = q ∧ SameFar o (m+2) z w ∧ Retained σ D o (m+2) z w ∧
      ∀ v, row σ z.level v = row σ q v → z.d v = w.d v := by
  let d : Labels := fun v => if row σ z.level v = row σ q v then z.d v else 0
  have rg : Routing σ D q d := by
    constructor
    · intro v hv
      unfold d
      split
      · next e => rw [← e]; exact (h.routing σ D).1 v hv
      exact valid_zero _ (b.1 _ hv)
    intro v hv
    simp [d,h.labels.2 _ hv]
  have eq (e : Wire) (he : e.1 ∉ cube o (m+2)) (t : Bool) :
      arc σ D z.level z.d t e = arc σ D q d t e := by
    have no : (endAt σ t e).1 ∉ cube o (m+1) :=
      fun h' => he (cube_step h' (symm_mem_cube (end_near σ t e)))
    simp only [arc, d, row_far σ same _ no, ite_true]
  obtain ⟨f,p⟩ := rg.paint σ D
  obtain ⟨g,pg,keep⟩ := preserve (D := {e : Wire | e.1 ∈ cube o (m+2)})
    (fun e he => ⟨eq e he false,eq e he true⟩)
    (rg.inv σ D _) (rg.inv σ D _) (h.painted σ D) p
  refine ⟨assemble q d g,assemble_good σ D b rg pg,assemble_level _ _ _,?_,?_,?_⟩
  · constructor
    · intro e he
      rw [assemble_level]
      exact same _ (fun u => he (cube_mono o (by omega) u))
    intro v hv
    have nv : v.1 ∉ cube o (m+1) := fun a => hv (cube_mono o (by omega) a)
    simp [assemble,d,row_far σ same _ nv]
  case refine_3 =>
    intro v hv
    simp [assemble,d,hv]
  intro S dis cl cr e he
  have eqg := keep S dis cl cr e he
  have ne : e.1 ∉ cube o (m+2) := Set.disjoint_left.mp dis he
  have u : z.level e = q e := same _ (fun v => ne (cube_mono o (by omega) v))
  change splitBit (q e) (g e) = z.x e
  rw [eqg,← u]
  exact (show ∀ x y, splitBit (mixed x y) x = x by decide) _ _
end

end DiamondDimerizationEntropy.PairGraph
