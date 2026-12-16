module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenCoordinates.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenSplit
public import DiamondDimerizationEntropy.SurfaceBracket

/-! Linear coordinates on the packed cubes, with the exterior
contribution separated. The coordinate is always the V-to-U mark,
irrespective of which endpoint is present. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Grid3 ColorVertex ClosedIce Finset SurfaceBlocks
open GridIce (diamond Bond fromCell toCell)
open scoped Classical
noncomputable section

def centered (x : Bool) := (x.toNat : ℝ) - 1/4

namespace Packing
variable {N I : Type} {r : Routing N} {w : Finset (Slot N)} {d : ℕ}
  (P : Packing d I r w)

def wire (a : Tile d) (s : Bool) (k : Fin 4) : Bond diamond (cube 0 d) :=
  if s then toCell _ _ a k else fromCell _ _ a k

def coord (k : Port N) : Score d I :=
  if h : P.Inside k.1.1 then
    { toFun := fun F => F h.choose.1 (wire h.choose.2 k.1.2 (P.port.symm k.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

theorem coord_in (i : I) (a : Tile d) (s : Bool) (k : Fin 4) (F : Fields d I) :
    P.coord ((P.loc (i,a),s),P.port k) F = F i (wire a s k) := by
  have h := P.placed i a
  rw [coord,dite_eq_left h]
  change F h.choose.1 (wire h.choose.2 s (P.port.symm (P.port k))) = _
  rw [P.loc.injective h.choose_spec,Equiv.symm_apply_apply]

theorem coord_out (k : Port N) (h : ¬P.Inside k.1.1) : P.coord k = 0 := dite_eq_right h

def extra (k : Port N) (e : P.Exterior) :=
  if P.Inside k.1.1 then 0 else centered (mark e.val k)

theorem extra_in (k : Port N) (h : P.Inside k.1.1) (e : P.Exterior) :
    P.extra k e = 0 := ite_eq_left h

theorem read_in (x : Sample d I P.Exterior) (i : I) (a : Tile d)
    (s : Bool) (k : Fin 4) :
    mark (P.assemble x).val ((P.loc (i,a),s),P.port k) = (x.2 i).val (wire a s k).val := by
  change P.joinRows x.1.val (fun j => rows (x.2 j)) (P.loc (i,a),s) (P.port k) = _
  rw [join_in,Equiv.symm_apply_apply]
  cases s <;> rfl

theorem read_out (x : Sample d I P.Exterior) (k : Port N) (h : ¬P.Inside k.1.1) :
    mark (P.assemble x).val k = mark x.1.val k :=
  congrFun (P.join_out x.1.val (fun i => rows (x.2 i)) k.1 h) _

theorem split_mark (k : Port N) (x : Sample d I P.Exterior) :
    centered (mark (P.assemble x).val k) =
      P.coord k (values x.2 - half d I) + P.extra k x.1 := by
  by_cases h : P.Inside k.1.1
  · rw [P.extra_in k h,add_zero]
    obtain ⟨⟨n,s⟩,j⟩ := k
    obtain ⟨⟨i,a⟩,rfl⟩ := (show P.Inside n from h)
    obtain ⟨k,rfl⟩ := P.port.surjective j
    rw [P.read_in,P.coord_in]
    rfl
  rw [P.coord_out k h,LinearMap.zero_apply,zero_add,P.read_out x k h,extra,ite_eq_right h]

theorem split_edge (p : Slot N) (x : Sample d I P.Exterior) :
    Replica.defect (incoming (P.assemble x).val (src p)) (incoming (P.assemble x).val (dst (r p))) =
      (P.coord (dst (r p)) - P.coord (src p)) (values x.2 - half d I) +
        (P.extra (dst (r p)) x.1 - P.extra (src p) x.1) := by
  have e (a b : Bool) : Replica.defect (!a) b = centered b - centered a := by
    cases a <;> cases b <;> norm_num [Replica.defect,centered]
  change Replica.defect (!(mark (P.assemble x).val (src p)))
    (mark (P.assemble x).val (dst (r p))) = _
  rw [e,split_mark,split_mark,LinearMap.sub_apply]
  ring

variable [Fintype N] [DecidableEq N]

class Covered : Prop where
  all : ∀ i, P.Inside i

omit [DecidableEq N] in
theorem extra_balanced [Covered P] (k : Port N) : ∑ e, P.extra k e = 0 :=
  sum_eq_zero fun _ _ => P.extra_in k (Covered.all (P:=P) _) _

def cut := w \ P.kept
def free := univ \ (P.kept.image src ∪ P.kept.image (dst ∘ r))

theorem free_pair {p : Slot N} (hp : p ∈ P.cut) :
    src p ∈ P.free ∧ dst (r p) ∈ P.free := by
  have out := (mem_sdiff.mp hp).2
  have h := routing_matching r (univ : Finset (Slot N))
  constructor
  · refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro e
    rcases mem_union.mp e with h₁|h₂
    · obtain ⟨q,hq,eq⟩ := mem_image.mp h₁
      exact out (h.inju (mem_univ _) (mem_univ _) eq ▸ hq)
    · obtain ⟨q,_,eq⟩ := mem_image.mp h₂
      exact h.apart p (mem_univ _) q (mem_univ _) eq.symm
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro e
  rcases mem_union.mp e with h₁|h₂
  · obtain ⟨q,_,eq⟩ := mem_image.mp h₁
    exact h.apart q (mem_univ _) p (mem_univ _) eq
  obtain ⟨q,hq,eq⟩ := mem_image.mp h₂
  exact out (h.injv (mem_univ q) (mem_univ p) eq ▸ hq)

def assembly [Covered P] : Assembly d I P.Exterior (Port N) (Slot N) where
  bit x := incoming (P.assemble x).val
  u := src
  v := dst ∘ r
  ports := P.free
  wires := P.cut
  matching := { routing_matching r P.cut with
    first := fun _ hp => (P.free_pair hp).1
    second := fun _ hp => (P.free_pair hp).2 }
  diff p := P.coord (dst (r p)) - P.coord (src p)
  rest p e := P.extra (dst (r p)) e - P.extra (src p) e
  balanced := fun p _ => by rw [sum_sub_distrib,extra_balanced,extra_balanced,sub_self]
  decompose p _ := P.split_edge p

end Packing
end
end DiamondDimerizationEntropy.OpenRouting
