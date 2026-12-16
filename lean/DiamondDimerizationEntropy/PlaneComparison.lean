module

public import DiamondDimerizationEntropy.RectEnergy

/-! Comparing a minimizing height with an affine upper barrier on a rectangle. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Patch
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner StripFlux
noncomputable section

variable {a b t : ℝ} {H G F : Pt → ℝ} {U V : Pt → Pt} {w : Pt}

theorem height_eq (hab : a < b) (ht : 0 < t)
    (h : Admissible (rect a b t) H U) (g : Admissible (rect a b t) G V)
    (bd : Same a b t H G) (he : U =ᵐ[μ.restrict (rect a b t)] V) :
    ∀ v ∈ rect a b t, H v = G v := by
  have hd : ∀ᵐ v ∂μ.restrict (rect a b t),
      HasDerivAt (fun z => H (v.1,z)-G (v.1,z)) 0 v.2 := by
    filter_upwards [h.grad,g.grad,he] with v hv gv hE
    rw [hE] at hv
    rw [← sub_self (-(V v).2)]
    exact hv.2.sub gv.2
  rw [rect,μ,← Measure.prod_restrict] at hd
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have eq : (fun y => H (y,z)) =ᵐ[volume.restrict (Icc a b)] fun y => G (y,z) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hd,ae_restrict_mem measurableSet_Icc] with y hy hey
    have hl := (h.lip.sub g.lip).comp
      (show ContDiff ℝ 1 (fun u : ℝ => (y,u)) by fun_prop).locallyLipschitz
    have hder : ∀ᵐ u ∂volume.restrict (Icc 0 z),
        HasDerivAt (fun v => H (y,v)-G (y,v)) 0 u :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hz.2) le_rfl) hy
    have e := line (g := fun _ => 0) hl hz.1 hder
    simp only [integral_zero,Function.comp_apply] at e
    have side := bd (y,0) ⟨⟨hey,left_mem_Icc.mpr ht.le⟩,.inr (.inr (.inl rfl))⟩
    change H (y,z) = G (y,z)
    linarith
  have hc := h.lip.continuous
  have gc := g.lip.continuous
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne eq
    (by fun_prop) (by fun_prop) hx

def Minimum (a b t : ℝ) (H : Pt → ℝ) (U : Pt → Pt) (F : Pt → ℝ) : Prop :=
  ∀ J W, Admissible (rect a b t) J W → Same a b t J H →
    value (rect a b t) F U ≤ value (rect a b t) F W

theorem compare (hab : a < b) (ht : 0 < t)
    (hc : ContinuousOn F triangle) (hf : ConvexOn ℝ triangle F) (hs : Curvature F)
    (h : Admissible (rect a b t) H U) (opt : Minimum a b t H U F)
    (g : Admissible (rect a b t) G (fun _ => w))
    (hi : w.1+w.2 < 1) (hj : w.1-w.2 < 1)
    (bd : ∀ x, edge a b t x → H x ≤ G x) :
    ∀ v ∈ rect a b t, H v ≤ G v := by
  have lowmin := opt _ _ (h.min g) (fun x hx => min_eq_left (bd x hx))
  have es := energy_sum (h.cost_int hc) (g.cost_int hc)
    ((h.min g).cost_int hc) ((h.max g).cost_int hc)
  have bd' : Same a b t (fun x => max (H x) (G x)) G :=
    fun x hx => max_eq_right (bd x hx)
  have mp := (h.max g).midpoint g
  have bp : Same a b t (fun x => (max (H x) (G x) + G x)/2) G := by
    intro x hx
    dsimp only
    rw [max_eq_right (bd x hx)]
    ring
  have lem := affine_min hab ht hc hf mp g bp
  have ct := contact hf hs
    (ae_of_all _ fun x => ⟨(h.max g).mem x,g.mem x⟩)
    ((h.max g).cost_int hc) (g.cost_int hc) (mp.cost_int hc) (by
      unfold value at es lowmin lem
      linarith)
  have e : high H G U (fun _ => w) =ᵐ[μ.restrict (rect a b t)] (fun _ => w) := by
    filter_upwards [ct] with v hv
    rcases hv with h|h|h
    · exact h
    · exact (hi.ne h.2).elim
    · exact (hj.ne h.2).elim
  intro x hx
  exact max_eq_right_iff.mp (height_eq hab ht (h.max g) g bd' e x hx)

end
end DiamondDimerizationEntropy.Patch
