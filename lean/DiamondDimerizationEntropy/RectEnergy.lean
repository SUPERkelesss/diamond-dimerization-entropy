module

public import DiamondDimerizationEntropy.Patch
public import Mathlib.Analysis.Convex.Integral

/-! Jensen inequality with the gradient average fixed by all four sides. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Patch
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner StripFlux
noncomputable section

def edge (a b t : ℝ) (x : Pt) := x ∈ rect a b t ∧
  (x.1 = a ∨ x.1 = b ∨ x.2 = 0 ∨ x.2 = t)
def Same (a b t : ℝ) (H G : Pt → ℝ) := ∀ x, edge a b t x → H x = G x

variable {a b t : ℝ} {H G F : Pt → ℝ} {U V : Pt → Pt} {w : Pt}

theorem Admissible.field_int (h : Admissible (rect a b t) H U) :
    IntegrableOn U (rect a b t) μ := by
  obtain ⟨B,hb⟩ := LogLocal.compact_triangle.isBounded.exists_norm_le
  exact Integrable.mono' (const_int B) h.meas.aestronglyMeasurable
    (ae_of_all _ fun v => hb _ (h.mem v))

theorem Admissible.cost_int (h : Admissible (rect a b t) H U) (hf : ContinuousOn F triangle) :
    IntegrableOn (fun x => F (U x)) (rect a b t) μ := by
  have hm : Measurable (fun v => F (U v)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp
      (h.meas.subtype_mk (h := h.mem))
  obtain ⟨B,hb⟩ := LogLocal.compact_triangle.exists_bound_of_continuousOn hf
  exact Integrable.mono' (const_int B) hm.aestronglyMeasurable
    (ae_of_all _ fun v => hb _ (h.mem v))

theorem fixed_average (hab : a ≤ b) (ht : 0 ≤ t)
    (h : Admissible (rect a b t) H U) (g : Admissible (rect a b t) G V)
    (bd : Same a b t H G) :
    (∫ x in rect a b t, U x ∂μ) = ∫ x in rect a b t, V x ∂μ := by
  apply Prod.ext
  · rw [fst_integral h.field_int, fst_integral g.field_int]
    change areaSum (normal U) a b t = areaSum (normal V) a b t
    unfold normal
    rw [horizontal h.lip hab h.field_int.integrable.fst (h.grad.mono fun _ hx => hx.1),
      horizontal g.lip hab g.field_int.integrable.fst (g.grad.mono fun _ hx => hx.1)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    dsimp only
    rw [bd (b,z) ⟨⟨right_mem_Icc.mpr hab,hz⟩,.inr (.inl rfl)⟩,
      bd (a,z) ⟨⟨left_mem_Icc.mpr hab,hz⟩,.inl rfl⟩]
  · rw [snd_integral h.field_int, snd_integral g.field_int]
    change areaSum (slope U) a b t = areaSum (slope V) a b t
    unfold StripFlux.slope
    rw [vertical h.lip ht h.field_int.integrable.snd (h.grad.mono fun _ hx => hx.2),
      vertical g.lip ht g.field_int.integrable.snd (g.grad.mono fun _ hx => hx.2)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [bd (x,0) ⟨⟨hx,left_mem_Icc.mpr ht⟩,.inr (.inr (.inl rfl))⟩,
      bd (x,t) ⟨⟨hx,right_mem_Icc.mpr ht⟩,.inr (.inr (.inr rfl))⟩]

theorem affine_min (hab : a < b) (ht : 0 < t) (hc : ContinuousOn F triangle)
    (hf : ConvexOn ℝ triangle F)
    (h : Admissible (rect a b t) H U)
    (g : Admissible (rect a b t) G (fun _ => w)) (bd : Same a b t H G) :
    value (rect a b t) F (fun _ => w) ≤ value (rect a b t) F U := by
  have hz : μ (rect a b t) ≠ 0 := by
    rw [rect,μ,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    exact mul_ne_zero (by simpa using hab) (by simpa using ht)
  have hfin : μ (rect a b t) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have he : (⨍ x in rect a b t, U x ∂μ) = w := by
    rw [setAverage_eq, fixed_average hab.le ht.le h g bd,← setAverage_eq]
    exact setAverage_const hz hfin w
  have le := hf.map_set_average_le hc LogLocal.compact_triangle.isClosed hz hfin
    (ae_of_all _ h.mem) h.field_int (h.cost_int hc)
  rw [he] at le
  have he' := mul_le_mul_of_nonneg_left le (measureReal_nonneg (μ := μ) (s := rect a b t))
  unfold value
  rw [setIntegral_const,← measure_smul_setAverage _ hfin]
  exact he'

end
end DiamondDimerizationEntropy.Patch
