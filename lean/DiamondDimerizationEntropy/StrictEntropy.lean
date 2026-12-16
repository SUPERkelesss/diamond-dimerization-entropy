module

public import DiamondDimerizationEntropy.DimerDilation
public import DiamondDimerizationEntropy.DimerRectangle
public import DiamondDimerizationEntropy.DimerObservation

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

open ThermodynamicLimit LogCoordinates

/-- All hypotheses of the angular rigidity theorem, deduced from the
periodic problem for the original sawtooth. -/
theorem tooth_data (he : sIh ≤ sIc) (s : Solved tooth U) :
    CornerLimit.Data (fun x z => U (x,z)) F := by
  obtain ⟨r,hr,h⟩ := s.near
  refine ⟨s.cone.horizontal,s.cone.vertical,s.cone.cone,tooth_decreasing he s,
    tooth_boundary s,slope U ∘ toPlane,r,hr,PhysicalPatch.admissible s.loc s.range,?_⟩
  intro K hc hb
  refine PhysicalPatch.transfer s.loc (h _ (hc.image toPlane_lip.continuous) ?_ hb) hc
  rintro _ ⟨p,_,rfl⟩
  exact toPlane_mem p

/-- For a sufficiently small modification the comparison rectangle
forces positive current, contradicting the odd-depth probes. -/
theorem impossible (he : sIh ≤ sIc) : False := by
  obtain ⟨W,w⟩ := tooth_trace.extension_exists
  obtain ⟨U,s,_⟩ := obtain_solution he w (show Odd 1 from ⟨0,rfl⟩)
  have dat := tooth_data he s
  obtain ⟨r,hr,hc⟩ := dat.boundary
  obtain ⟨ρ,hρ,hsmall,top⟩ := CornerLimit.small_barrier dat Prism.bulk_nonneg DimerCost.cost
    DimerCost.curvature.offSides (show 0 < min r (1/8) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have sides (x : ℝ) (hx : |x| ≤ 4*ρ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) ρ) :
      U (x,z) ≤ min x 0 := by
    obtain ⟨e,b⟩ := hc x (hx.trans_lt h₁)
    exact (b z hz.1 (by linarith [hz.2])).2.trans_eq e
  obtain ⟨g,t,b⟩ := modified_trace hρ h₂
  obtain ⟨Y,y⟩ := t.extension_exists
  obtain ⟨V,v,_⟩ := obtain_solution he y (show Odd 1 from ⟨0,rfl⟩)
  have bd : Insertion.Bottom V (Insertion.modified ρ) :=
    fun x hx z hz => (v.bottom x z hz).trans (b x hx)
  have h := Insertion.inserted DimerCost.density hρ (by linarith only [h₂])
    s.minimizer (tooth_bottom s) v.minimizer bd v.flux
    (v.rectangle (by linarith only [h₂]) (by linarith only [h₂]) ρ) top sides
  exact v.excludes_insertion he h

end
end DiamondDimerizationEntropy.DimerPlane

namespace DiamondDimerizationEntropy.ThermodynamicLimit

/-- Strict comparison of the two dimer entropies per atom. -/
theorem sIc_lt_sIh : sIc < sIh := lt_of_not_ge DimerPlane.impossible

end DiamondDimerizationEntropy.ThermodynamicLimit
