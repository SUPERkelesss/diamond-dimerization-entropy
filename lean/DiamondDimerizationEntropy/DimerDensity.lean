module

public import DiamondDimerizationEntropy.DimerOptimizer
public import DiamondDimerizationEntropy.DimerCenter

/-! Convexity of the projected cost. If two lifts share an edge both
entropies vanish. Off the two sloping sides the middle fibre has positive
length and hence supports strictly positive entropy. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DimerCost
open Set Filter Topology Cylinder AngularCorner PairGraph Prism Mesh FacetStrict
noncomputable section
variable {u v : Pt} {a b g : ℝ}

theorem row_mix {r s : ℝ} (one : r+s = 1) (u v : Pt) (a b : ℝ) :
    row (r • u + s • v) (r*a+s*b) = PairGraph.mix r s (row u a) (row v b) := by
  funext i
  fin_cases i <;> simp [row,PairGraph.mix,smul_eq_mul] <;> linarith

theorem triangle_convex : Convex ℝ triangle := by
  intro u hu v hv r s hr hs h
  have m := mix_mem (A_row hu) (A_row hv) hr hs h
  rw [← row_mix h] at m
  exact (row_mem.mp m).1

theorem F_convex : ConvexOn ℝ triangle F := by
  refine ⟨triangle_convex,?_⟩
  intro u hu v hv r s hr hs h
  have m := mix_mem (A_row hu) (A_row hv) hr hs h
  rw [← row_mix h] at m
  have l := F_min (row_mem.mp m).1 (row_mem.mp m).2
  rw [row_mix h] at l
  rw [F_eq hu,F_eq hv,smul_eq_mul,smul_eq_mul]
  refine l.trans ?_
  unfold charge
  linarith only [entropy_mix (A_row hu) (A_row hv) hr hs h,
    congrArg (fun x => x * bulkP 0) h]

theorem cost : AngularDomination.Cost F (bulkP 0) :=
  ⟨F_continuous,F_convex,fun _ hu _ hv => (sub_le_self _ (F_bounds hv).1).trans (F_bounds hu).2⟩

theorem mid_mem (hu : u ∈ triangle) (hv : v ∈ triangle) : mid u v ∈ triangle := by
  exact (row_mem.mp (by rw [row_mid]; exact midpoint_mem (A_row hu) (A_row hv) :
    row (mid u v) ((A u+A v)/2) ∈ domain)).1

theorem cap_mid (hu : u ∈ triangle) (hv : v ∈ triangle) (nt : ¬ Touch u v) :
    0 < cap (mid u v) := by
  obtain ⟨lu,ru,su⟩ := hu
  obtain ⟨lv,rv,sv⟩ := hv
  unfold cap mid
  simp only [sub_pos,abs_lt]
  constructor
  · by_contra! h
    exact nt (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
  by_contra! h
  exact nt (Or.inr (Or.inl ⟨by linarith,by linarith⟩))

theorem F_lt (hu : u ∈ triangle) (hc : 0 < cap u) : F u < bulkP 0 := by
  have l : 0 ∈ fibre u := ⟨le_rfl,hc.le⟩
  have r : cap u ∈ fibre u := ⟨hc.le,le_rfl⟩
  have p := strict_fibre hu l r hc.ne
  have hl := entropy_nonneg (row_mem.mpr ⟨hu,l⟩)
  have hr := entropy_nonneg (row_mem.mpr ⟨hu,r⟩)
  exact (F_min hu (fibre_mid l r)).trans_lt (sub_lt_self _ (by linarith only [p,hl,hr]))

theorem curvature : Curvature F := by
  intro u hu v hv nt
  have w := mid_mem hu hv
  have d := A_row hu
  have e := A_row hv
  have n : row u (A u) ≠ row v (A v) := by
    intro h
    apply nt
    left
    have p := congrFun h 3
    have j := congrFun h 1
    have k := congrFun h 2
    simp [row] at p j k
    exact Prod.ext p (by linarith)
  by_cases off : ∀ i j, i ≠ j → Shared (row u (A u) i) (row v (A v) i) →
      ¬ Shared (row u (A u) j) (row v (A v) j)
  · have l := midpoint_mem d e
    rw [← row_mid] at l
    have f := F_min w (row_mem.mp l).2
    rw [row_mid] at f
    rw [F_eq hu,F_eq hv]
    unfold charge at f ⊢
    linarith only [f,entropy_strict d e n off]
  push Not at off
  obtain ⟨i,j,ne,hi,hj⟩ := off
  have z := entropy_edge d ne ⟨rfl,hi.2⟩ ⟨rfl,hj.2⟩
  have y := entropy_edge e ne ⟨rfl,hi.1 ▸ hi.2⟩ ⟨rfl,hj.1 ▸ hj.2⟩
  rw [F_eq hu,F_eq hv,charge,charge,z,y]
  linarith only [F_lt w (cap_mid hu hv nt)]

theorem density : Patch.Density F :=
  ⟨fun _ hu => (F_bounds hu).1,F_continuous.continuousOn,F_convex,curvature⟩

theorem center_mem : ((1/4,0) : Pt) ∈ triangle := by norm_num [triangle]

theorem F_zero : F (1/4,0) = 0 := by
  have h : 1/4 ∈ fibre (1/4,0) := by norm_num [fibre,cap]
  have p := F_min center_mem h
  rw [charge,show row (1/4,0) (1/4) = fun _ => 1/4 by
      funext i; fin_cases i <;> norm_num [row],entropy_center,sub_self] at p
  exact p.antisymm (F_bounds center_mem).1

theorem F_only (h : u ∈ triangle) (z : F u = 0) : u = (1/4,0) := by
  have e : row u (A u) ∈ contacts 0 := by
    rw [F_eq h,charge] at z
    apply (contact_iff (A_row h)).mpr
    simp [work,sub_eq_zero.mp z]
  have c := center_contact e
  have p := congrFun c 3
  have j := congrFun c 1
  have k := congrFun c 2
  simp [row] at p j k
  exact Prod.ext (by simpa using p) (by dsimp; linarith)

end
end DiamondDimerizationEntropy.DimerCost
