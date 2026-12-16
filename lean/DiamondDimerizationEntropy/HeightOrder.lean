module

public import DiamondDimerizationEntropy.Patch

/-! Comparison principle on the half-cylinder, using the weighted-square uniqueness. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Patch
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner
noncomputable section

structure Density (F : Pt → ℝ) : Prop where
  nn : ∀ u ∈ triangle, 0 ≤ F u
  cont : ContinuousOn F triangle
  convex : ConvexOn ℝ triangle F
  strict : Curvature F

def Increment (H : Pt → ℝ) (m : ℝ) : Prop := ∀ v, H (X 1 v) = H v + m
def FiniteCost (F : Pt → ℝ) (U : Pt → Pt) : Prop :=
  Integrable (fun x => F (U x)) (μ.restrict strip)

structure Minimizer (F H : Pt → ℝ) (U : Pt → Pt) (m : ℝ) : Prop where
  adm : Admissible strip H U
  period : Increment H m
  finite : FiniteCost F U
  optimal : ∀ G V, Admissible strip G V → Increment G m → FiniteCost F V →
    (∀ v : Pt, v.2 ≤ 0 → G v = H v) → value strip F U ≤ value strip F V

variable {F H G : Pt → ℝ} {U V : Pt → Pt} {m : ℝ}

lemma finite_compare {J : Pt → ℝ} {W : Pt → Pt} (d : Density F)
    (h : FiniteCost F U) (g : FiniteCost F V) (j : Admissible strip J W)
    (le : ∀ x, F (W x) ≤ F (U x)+F (V x)) : FiniteCost F W := by
  have hm : Measurable (fun v => F (W v)) :=
    (continuousOn_iff_continuous_domRestrict.mp d.cont).measurable.comp
      (j.meas.subtype_mk (h := j.mem))
  unfold FiniteCost at h g ⊢
  exact (h.add g).mono_nonneg hm.aestronglyMeasurable (ae_of_all _ fun _ => d.nn _ (j.mem _))
    (ae_of_all _ le)

lemma Minimizer.agrees (d : Density F) (h : Minimizer F H U m)
    (g : Admissible strip G V) (pg : Increment G m) (ig : FiniteCost F V)
    (bd : ∀ v : Pt, v.2 ≤ 0 → G v = H v) (eq : value strip F V ≤ value strip F U)
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) : H (x,z) = G (x,z) := by
  have midA := h.adm.midpoint g
  have midP : Increment (fun v => (H v + G v)/2) m := by
    intro v
    dsimp only
    rw [h.period, pg]
    ring
  have midI := finite_compare d h.finite ig midA (fun v => by
    linarith [cost_mid d.convex (h.adm.mem v) (g.mem v),
      d.nn _ (h.adm.mem v),d.nn _ (g.mem v)])
  have low := h.optimal _ _ midA midP midI (fun v hv => by
    rw [bd _ hv]
    ring)
  refine Cylinder.unique h.adm.lip g.lip h.period pg (fun v hv => (bd v hv).symm)
    d.convex d.strict ?_ h.finite ig midI ?_ hx hz
  · filter_upwards [h.adm.grad,g.grad] with v hv gv
    exact ⟨h.adm.mem v,g.mem v,hv,gv⟩
  · unfold value at eq low
    linarith

theorem order (d : Density F) (h : Minimizer F H U m) (g : Minimizer F G V m)
    (bd : ∀ v : Pt, v.2 ≤ 0 → H v ≤ G v)
    {x z : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hz : 0 ≤ z) : H (x,z) ≤ G (x,z) := by
  have lo := h.adm.min g.adm
  have hi := h.adm.max g.adm
  have ilo := finite_compare d h.finite g.finite lo (fun v => by
    unfold low
    split <;> linarith [d.nn _ (h.adm.mem v),d.nn _ (g.adm.mem v)])
  have ihi := finite_compare d h.finite g.finite hi (fun v => by
    unfold high
    split <;> linarith [d.nn _ (h.adm.mem v),d.nn _ (g.adm.mem v)])
  have plo : Increment (fun v => min (H v) (G v)) m := by
    intro v
    simp only [h.period v,g.period v,min_add_add_right]
  have phi : Increment (fun v => max (H v) (G v)) m := by
    intro v
    simp only [h.period v,g.period v,max_add_add_right]
  have hm := g.optimal _ _ hi phi ihi (fun v hv => max_eq_right (bd v hv))
  have hs := energy_sum (H := H) (G := G) h.finite g.finite ilo ihi
  have bound (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : H (u,z) ≤ G (u,z) :=
    min_eq_left_iff.mp (h.agrees d lo plo ilo (fun v hv => min_eq_left (bd v hv))
      (by linarith) hu hz).symm
  rcases le_total 0 x with hx0|hx0
  · exact bound x ⟨hx0,hx.2⟩
  · have h' : H (X 1 (x,z)) ≤ G (X 1 (x,z)) :=
      bound (x+1) ⟨by linarith [hx.1],by linarith⟩
    rw [h.period,g.period] at h'
    exact le_of_add_le_add_right h'

end
end DiamondDimerizationEntropy.Patch
