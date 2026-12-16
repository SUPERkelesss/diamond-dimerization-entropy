module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogStability.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogLocal
public import DiamondDimerizationEntropy.LogWeak
public import DiamondDimerizationEntropy.LogWidths
public import DiamondDimerizationEntropy.LogFirstVariation

/-! Stability of compact local minimality under locally uniform
convergence. There is no differentiability or strict convexity assumption
on the energy and the period of the approximants may grow. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogStability
open Set Filter Topology MeasureTheory LogLocal LogGeometry SlabIntegral AngularDomination
noncomputable section

def Expanding (L : P → ℝ) (f : ℕ → LogGeometry.Field) : Prop :=
  ∀ K : Set P, IsCompact K → ∀ᶠ n in atTop, Minimizes L K (f n)

variable {D : ℝ} {U : ℕ → P → ℝ} {V : P → ℝ}
  {f : ℕ → LogGeometry.Field} {g : LogGeometry.Field} {L : P → ℝ}

theorem stable (cost : Cost L D) (hu : ∀ n, Admissible (U n) (f n))
    (hv : Admissible V g) (lim : TendstoLocallyUniformly U V atTop)
    (opt : Expanding L f) :
    ReserveIntegral.minimizes μ L weight g compactTests := by
  classical
  obtain ⟨lv,mg,dv,hg⟩ := hv
  have lu (n) := (hu n).1
  have mf (n) := (hu n).2.1
  have df (n) := (hu n).2.2.1
  have hf (n) := (hu n).2.2.2
  have cvg : WeakEnergy.Weak μ f g := LogWeak.weak lu lv lim df dv mf mg hf hg
  rintro z ⟨mz,W,hW,lw,dw⟩ he
  obtain ⟨K,hk,sub,ε,ep,bd,eq⟩ := LogWidths.widths (fun n => (lu n).continuous)
    lv.continuous lw.continuous hW lim
  have loc : Admissible (V+W) (g+z) := ⟨lv.add lw,mg.add mz,dv.add dw,he⟩
  let A := fun n => active K (U n) (V+W) (ε n)
  let B := Function.support W
  have ma (n) : MeasurableSet (A n) :=
    measurable_active hk (lu n).continuous loc.1.continuous _
  have mb : MeasurableSet B := (isOpen_ne_fun lw.continuous continuous_const).measurableSet
  have he' : ∀ᵐ x ∂μ, (g+z) x ∈ AngularCorner.triangle := he
  have hn : ∀ᵐ x ∂μ, 0 ≤ K.indicator weight x := by
    filter_upwards with x
    rw [indicator_apply]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have result := WeakExchange.comparison compact_triangle cost.continuous cost.convex
    mg hg mf hf cvg (mg.add mz) he' (integrable_weight hk) hn ma mb eq (by
      filter_upwards [opt K hk] with n hh
      exact clamped cost.continuous hk (hu n) loc hh (ep n) (bd n))
  have off : ∀ᵐ x ∂μ, x ∉ B → z x = 0 := by
    filter_upwards [LogCoincidence.zero lw dw] with x hx
    exact fun h => hx (not_ne_iff.mp h)
  obtain ⟨i,e⟩ := LogLocal.change cost.continuous hk mb sub mg (mg.add mz) hg he'
    (.of_forall fun _ _ => rfl) off
  exact ⟨i,e.symm ▸ sub_nonneg.mpr result⟩

end
end DiamondDimerizationEntropy.LogStability
