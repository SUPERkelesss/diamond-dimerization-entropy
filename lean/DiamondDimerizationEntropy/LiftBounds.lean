module

public import DiamondDimerizationEntropy.Honeycomb
public import DiamondDimerizationEntropy.StripFlux
public import DiamondDimerizationEntropy.LogLocal

/-! Direct lower bounds for the shear current q on each part of the new trace. -/
@[expose] public section
namespace DiamondDimerizationEntropy.StripFlux
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner Honeycomb
noncomputable section

/-- A(p,j) is the zero-offset occupation in the optimizing lift.
Only the values on the compact triangle are used. -/
structure Lift (A : Pt → ℝ) : Prop where
  cont : ContinuousOn A triangle
  pos : ∀ u ∈ triangle, 0 ≤ A u
  cap : ∀ u ∈ triangle, A u + u.1 + |u.2| ≤ 1
  face : ∃ S, SineSupport S ∧ ∀ u ∈ triangle, u.1 = 0 →
    BestAtDifference S (A u) ((1-A u+u.2)/2) ((1-A u-u.2)/2)

variable {A : Pt → ℝ} {U : Pt → Pt} {H : Pt → ℝ} {a b t ρ : ℝ}

def flow (A : Pt → ℝ) (u : Pt) := 1/4-A u

lemma Lift.endpoint (h : Lift A) (u : Pt) (hu : u ∈ triangle) (hz : u.1 = 0) :
    -1/12 ≤ flow A u := by
  obtain ⟨S,hs,hopt⟩ := h.face
  have hb := h.cap _ hu
  have hn := zero_response hs (h.pos _ hu) (b := (1-A u+u.2)/2) (c := (1-A u-u.2)/2)
    (by linarith [neg_le_abs u.2]) (by linarith [le_abs_self u.2])
    (by ring) (hopt _ hu hz)
  unfold flow
  linarith

theorem Lift.near (h : Lift A) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ triangle, -1/12 - ε - K*u.1 ≤ flow A u := by
  let _ : CompactSpace triangle := isCompact_iff_compactSpace.mp LogLocal.compact_triangle
  let r := fun u : triangle => flow A u + 1/12
  let p := fun u : triangle => u.val.1
  have hr : Continuous r :=
    (continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp h.cont)).add continuous_const
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hlo (u : triangle) : -1 ≤ r u := by
    unfold r flow
    linarith [h.cap _ u.property,u.property.1,abs_nonneg u.val.2]
  have hz (u : triangle) (hu : p u = 0) : 0 ≤ r u := by
    unfold r
    linarith [h.endpoint _ u.property hu]
  obtain ⟨K,hK,hb⟩ := Corner.endpoint_minorant hr hp (fun u => u.property.1) hlo hz he
  refine ⟨K,hK,?_⟩
  intro u hu
  have e : -ε-K*u.1 ≤ flow A u + 1/12 := hb ⟨u,hu⟩
  linarith

def normal (U : Pt → Pt) (v : Pt) := (U v).1
def slope (U : Pt → Pt) (v : Pt) := (U v).2
def current (A : Pt → ℝ) (U : Pt → Pt) (v : Pt) := flow A (U v)

structure Field (H : Pt → ℝ) (U : Pt → Pt) : Prop where
  lip : LocallyLipschitz H
  vert : VerticalBound H
  meas : Measurable U
  mem : ∀ v, U v ∈ triangle
  grad : ∀ᵐ v ∂μ, 0 < v.2 → Grad H v (normal U v) (-slope U v)

lemma const_int (c : ℝ) : IntegrableOn (fun _ => c) (rect a b t) μ :=
  continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma Field.int (h : Field H U) (f : Pt → ℝ) (hf : ContinuousOn f triangle) :
    IntegrableOn (fun v => f (U v)) (rect a b t) μ := by
  have hm : Measurable (fun v => f (U v)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp
      (h.meas.subtype_mk (h := h.mem))
  obtain ⟨B,hb⟩ := LogLocal.compact_triangle.exists_bound_of_continuousOn hf
  exact Integrable.mono' (const_int B) hm.aestronglyMeasurable
    (ae_of_all _ fun v => hb _ (h.mem v))

lemma Field.ip (h : Field H U) : IntegrableOn (normal U) (rect a b t) μ :=
  h.int Prod.fst continuous_fst.continuousOn

lemma Field.ij (h : Field H U) : IntegrableOn (slope U) (rect a b t) μ :=
  h.int Prod.snd continuous_snd.continuousOn

lemma Field.iq (h : Field H U) (ha : Lift A) : IntegrableOn (current A U) (rect a b t) μ :=
  h.int (flow A) (continuousOn_const.sub ha.cont)

lemma Field.grad_on (h : Field H U) :
    ∀ᵐ v ∂μ.restrict (rect a b t), Grad H v (normal U v) (-slope U v) := by
  filter_upwards [ae_restrict_of_ae h.grad,ae_restrict_of_ae (avoid_level 0),
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with v hg hv hs
  exact hg (lt_of_le_of_ne hs.2.1 hv.symm)

lemma Field.error (h : Field H U) (hab : a ≤ b) (ht : 0 ≤ t) :
    t*(H (b,0)-H (a,0))-2*t^2 ≤ areaSum (normal U) a b t ∧
    areaSum (normal U) a b t ≤ t*(H (b,0)-H (a,0))+2*t^2 :=
  bound h.lip h.vert hab ht h.ip ((h.grad_on (a := a) (b := b) (t := t)).mono fun _ hv => hv.1)

end
end DiamondDimerizationEntropy.StripFlux
