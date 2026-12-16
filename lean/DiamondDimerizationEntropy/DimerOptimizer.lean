module

public import DiamondDimerizationEntropy.DimerSlope

/-! Continuity up to the vertices, including collapsed fibres.
The projection argument is adapted from the ice project's DiamondBackground.
Truncating the candidate occupation avoids division by a vanishing width. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DimerCost
open Set Filter Topology Cylinder AngularCorner PairGraph Prism Mesh FacetStrict
noncomputable section
variable {u v : Pt} {a b g : ℝ}

private def trial (u : Pt) (a : ℝ) := min a (cap u)

private theorem trial_mem (hu : u ∈ triangle) (ha : a ∈ Icc (0:ℝ) 1) :
    trial u a ∈ fibre u :=
  ⟨le_min ha.1 (cap_nonneg hu),min_le_right _ _⟩

private theorem own_trial (ha : a ∈ fibre u) : trial u a = a := min_eq_left ha.2

theorem pick_continuous :
    ContinuousOn (fun p : Pt × ℝ => pick p.1 p.2) (triangle ×ˢ univ) := by
  let X := ↥(triangle ×ˢ (univ : Set ℝ))
  let J := Icc (0:ℝ) 1
  let : CompactSpace ↥J := isCompact_iff_compactSpace.mp isCompact_Icc
  let W := fun q : X × ↥J => trial q.1.val.1 q.2.val
  let P := fun q : X × ↥J => E q.1.val.1 q.1.val.2 (W q)
  have cw : Continuous W := by unfold W trial cap X; fun_prop
  have cp : Continuous P := by
    have cu : Continuous (fun q : X × ↥J => q.1.val.1) := by unfold X; fun_prop
    have cg : Continuous (fun q : X × ↥J => q.1.val.2) := by unfold X; fun_prop
    exact continuous_E cu cg cw (fun q => q.1.property.1)
      (fun q => trial_mem q.1.property.1 q.2.property)
  let G := {q : X × ↥J | ∀ v : ↥J, P q ≤ P (q.1,v)}
  have closed : IsClosed G := by
    unfold G
    rw [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le cp (cp.comp (continuous_fst.prodMk continuous_const))
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro s hs
  have e : (triangle ×ˢ univ).domRestrict (fun p : Pt × ℝ => pick p.1 p.2) ⁻¹' s =
      Prod.fst '' (G ∩ W ⁻¹' s) := by
    ext p
    obtain ⟨hw,l⟩ := picked p.property.1 p.val.2
    have h : pick p.val.1 p.val.2 ∈ J := ⟨hw.1,hw.2.trans (cap_le p.property.1)⟩
    constructor
    · intro h'
      refine ⟨(p,⟨_,h⟩),⟨?_,?_⟩,rfl⟩
      · intro v
        change E _ _ (trial _ (pick p.val.1 p.val.2)) ≤ _
        rw [own_trial hw]
        exact l _ (trial_mem p.property.1 v.property)
      change trial _ (pick p.val.1 p.val.2) ∈ s
      rw [own_trial hw]
      exact h'
    rintro ⟨⟨p,v⟩,⟨hv,hs'⟩,rfl⟩
    have hn := hv (⟨_,h⟩ : ↥J)
    change E _ _ (trial _ v.val) ≤ E _ _ (trial _ (pick p.val.1 p.val.2)) at hn
    rw [own_trial hw] at hn
    change pick p.val.1 p.val.2 ∈ s
    rw [← unique p.property.1 (trial_mem p.property.1 v.property) hn]
    exact hs'
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter (hs.preimage cw))

theorem value_continuous :
    ContinuousOn (fun p : Pt × ℝ => E p.1 p.2 (pick p.1 p.2)) (triangle ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_E continuous_subtype_val.fst continuous_subtype_val.snd
    (continuousOn_iff_continuous_domRestrict.mp pick_continuous) (fun p => p.property.1)
    (fun p => (picked p.property.1 p.val.2).1)

def projectSlope (u : Pt) : Pt :=
  let x := max 0 (min u.1 1)
  (x,max (x-1) (min u.2 (1-x)))

private theorem projectSlope_mem (u : Pt) : projectSlope u ∈ triangle := by
  let x := max 0 (min u.1 1)
  have h : x ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have l : x-1 ≤ max (x-1) (min u.2 (1-x)) := le_max_left _ _
  have t : max (x-1) (min u.2 (1-x)) ≤ 1-x := max_le (by linarith) (min_le_right _ _)
  refine ⟨le_max_left _ _,?_,?_⟩
  · change x + max (x-1) (min u.2 (1-x)) ≤ 1
    linarith
  change x - max (x-1) (min u.2 (1-x)) ≤ 1
  linarith

private theorem projectSlope_eq (h : u ∈ triangle) : projectSlope u = u := by
  obtain ⟨l,r,t⟩ := h
  unfold projectSlope
  simp only [min_eq_left (show u.1 ≤ 1 by linarith),max_eq_right l,
    min_eq_left (show u.2 ≤ 1-u.1 by linarith),
    max_eq_right (show u.1-1 ≤ u.2 by linarith)]

def A (u : Pt) := pick (projectSlope u) 0
def F (u : Pt) := charge (row (projectSlope u) (A u))

theorem A_eq (hu : u ∈ triangle) : A u = pick u 0 := by rw [A,projectSlope_eq hu]
theorem F_eq (hu : u ∈ triangle) : F u = charge (row u (A u)) := by rw [F,projectSlope_eq hu]

theorem A_continuous : Continuous A := by
  have c : Continuous (fun u => (projectSlope u,(0:ℝ))) := by unfold projectSlope; fun_prop
  exact pick_continuous.comp_continuous c (fun p => ⟨projectSlope_mem p,mem_univ _⟩)

theorem A_mem (hu : u ∈ triangle) : A u ∈ fibre u := by
  rw [A_eq hu]
  exact (picked hu _).1

theorem A_row (hu : u ∈ triangle) : row u (A u) ∈ domain := row_mem.mpr ⟨hu,A_mem hu⟩

theorem F_continuous : Continuous F := by
  have c : Continuous projectSlope := by unfold projectSlope; fun_prop
  exact continuous_const.sub (entropy_continuous.comp_continuous (continuous_row c A_continuous)
    (fun p => row_mem.mpr ⟨projectSlope_mem p,(picked (projectSlope_mem p) 0).1⟩))

theorem F_bounds (hu : u ∈ triangle) : 0 ≤ F u ∧ F u ≤ bulkP 0 := by
  rw [F_eq hu]
  exact charge_bounds (A_row hu)

theorem F_min (hu : u ∈ triangle) (ha : a ∈ fibre u) : F u ≤ charge (row u a) := by
  rw [F_eq hu,A_eq hu]
  simpa [E] using (picked hu 0).2 a ha

theorem F_unique (hu : u ∈ triangle) (ha : a ∈ fibre u) (h : charge (row u a) ≤ F u) :
    a = A u := by
  rw [F_eq hu,A_eq hu] at h
  rw [A_eq hu]
  exact unique hu ha (by simpa [E] using h)

end
end DiamondDimerizationEntropy.DimerCost
