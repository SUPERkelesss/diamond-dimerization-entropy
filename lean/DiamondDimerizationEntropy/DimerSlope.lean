module

public import DiamondDimerizationEntropy.MeshBlend
public import DiamondDimerizationEntropy.GibbsStrict
public import DiamondDimerizationEntropy.HeightOrder

/-! The scalar slope triangle and its interval of dimer lifts.
The first slope is the vertical occupation itself, prior to centering.
The fibre coordinate is the zero-offset occupation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DimerCost
open Set Filter Topology Cylinder AngularCorner PairGraph Prism Mesh FacetStrict
noncomputable section
variable {u v : Pt} {a b g : ℝ}

def cap (u : Pt) := 1 - u.1 - |u.2|
def fibre (u : Pt) := Icc (0:ℝ) (cap u)
def row (u : Pt) (a : ℝ) : Tilt :=
  ![a, (1-u.1-a+u.2)/2, (1-u.1-a-u.2)/2, u.1]
def response (u : Pt) (a : ℝ) := 1/4 - a - (u.1-1/4)/3
def E (u : Pt) (g a : ℝ) := charge (row u a) - g * response u a

theorem cap_nonneg (h : u ∈ triangle) : 0 ≤ cap u := by
  obtain ⟨p,j,k⟩ := h
  unfold cap
  rw [sub_nonneg,abs_le]
  constructor <;> linarith

theorem cap_le (h : u ∈ triangle) : cap u ≤ 1 := by
  unfold cap
  linarith [h.1,abs_nonneg u.2]

theorem row_marks (u : Pt) (a : ℝ) :
    row u a = marks true (u.1-1/4) u.2 (1/4-a) := by
  funext i
  fin_cases i <;> simp [row,Mesh.marks] <;> ring

theorem row_mem : row u a ∈ domain ↔ u ∈ triangle ∧ a ∈ fibre u := by
  rw [row_marks,marks_mem]
  simp only [orient_true,fibre,cap,triangle,mem_ofPred_eq,mem_Icc]
  constructor
  · rintro ⟨l,r,h⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> linarith [le_abs_self u.2,neg_le_abs u.2]
  rintro ⟨⟨p,j,k⟩,l,r⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem continuous_row {X : Type*} [TopologicalSpace X] {U : X → Pt} {W : X → ℝ}
    (cu : Continuous U) (cw : Continuous W) : Continuous (fun p => row (U p) (W p)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [row] <;> fun_prop

theorem continuous_E {X : Type*} [TopologicalSpace X] {U : X → Pt} {G W : X → ℝ}
    (cu : Continuous U) (cg : Continuous G) (cw : Continuous W)
    (hu : ∀ p, U p ∈ triangle) (hw : ∀ p, W p ∈ fibre (U p)) :
    Continuous (fun p => E (U p) (G p) (W p)) := by
  have c := entropy_continuous.comp_continuous (continuous_row cu cw)
      (fun p => row_mem.mpr ⟨hu p,hw p⟩)
  exact (continuous_const.sub c).sub
    (cg.mul (show Continuous (fun p => response (U p) (W p)) by unfold response; fun_prop))

theorem row_mid (u v : Pt) (a b : ℝ) :
    row (mid u v) ((a+b)/2) = midpoint (row u a) (row v b) := by
  funext i
  fin_cases i <;> simp [row,mid,PairGraph.midpoint] <;> ring

theorem row_middle (u : Pt) (a b : ℝ) :
    row u ((a+b)/2) = midpoint (row u a) (row u b) := by
  simpa [mid] using row_mid u u a b

theorem fibre_mid (ha : a ∈ fibre u) (hb : b ∈ fibre u) : (a+b)/2 ∈ fibre u := by
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem strict_fibre (hu : u ∈ triangle) (ha : a ∈ fibre u) (hb : b ∈ fibre u)
    (ne : a ≠ b) :
    (entropy (row u a) + entropy (row u b))/2 < entropy (row u ((a+b)/2)) := by
  have onlyLast (i : Fin 4) (h : row u a i = row u b i) : i = 3 := by
    fin_cases i <;> simp [row] at h ⊢ <;> exact ne (by linarith)
  rw [row_middle]
  exact entropy_strict (row_mem.mpr ⟨hu,ha⟩) (row_mem.mpr ⟨hu,hb⟩)
    (fun e => ne (congrFun e 0)) (fun i j n s t =>
      n ((onlyLast _ s.1).trans (onlyLast _ t.1).symm))

theorem E_strict (hu : u ∈ triangle) (ha : a ∈ fibre u) (hb : b ∈ fibre u) (ne : a ≠ b)
    (g : ℝ) : E u g ((a+b)/2) < (E u g a + E u g b)/2 := by
  unfold E charge response
  linarith only [strict_fibre hu ha hb ne]

theorem minimum (hu : u ∈ triangle) (g : ℝ) :
    ∃ a ∈ fibre u, ∀ v ∈ fibre u, E u g a ≤ E u g v := by
  have c : ContinuousOn (E u g) (fibre u) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_E continuous_const continuous_const continuous_subtype_val
      (fun _ => hu) (fun p => p.property)
  obtain ⟨w,hw,h⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,cap_nonneg hu⟩ c
  exact ⟨w,hw,fun _ hv => h hv⟩

open scoped Classical in
def pick (u : Pt) (g : ℝ) := if h : u ∈ triangle then (minimum h g).choose else 0

theorem picked (hu : u ∈ triangle) (g : ℝ) :
    pick u g ∈ fibre u ∧ ∀ v ∈ fibre u, E u g (pick u g) ≤ E u g v := by
  unfold pick
  rw [dite_eq_left hu]
  exact (minimum hu g).choose_spec

theorem unique (hu : u ∈ triangle) (ha : a ∈ fibre u)
    (h : E u g a ≤ E u g (pick u g)) : a = pick u g := by
  by_contra ne
  obtain ⟨hm,hm'⟩ := picked hu g
  linarith only [E_strict hu ha hm ne g,h,hm' _ (fibre_mid ha hm)]

end
end DiamondDimerizationEntropy.DimerCost
