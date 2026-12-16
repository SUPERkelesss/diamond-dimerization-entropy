import DiamondDimerizationEntropy.DimerObservation

/-!
Two minimizers need not be identified as heights to compare a strip.
Only the zero-offset occupation A enters the observed current, and
it vanishes on both exceptional sides of the triangle. This file
uses the pointwise convexity gap, without the weighted square identity.
-/
namespace DiamondDimerizationEntropy.ShortCurrent
open Set MeasureTheory SlabIntegral AngularCorner Cylinder DimerCost
open DimerPlane (Solved field)
open Patch (Minimizer FiniteCost value finite_compare)
noncomputable section

theorem same_lift {u v : Pt} (hu : u ∈ triangle) (hv : v ∈ triangle)
    (h : Touch u v) : A u = A v := by
  obtain ⟨a,b⟩ := A_mem hu
  obtain ⟨c,d⟩ := A_mem hv
  unfold cap at b d
  rcases h with rfl | ⟨l,r⟩ | ⟨l,r⟩
  · rfl
  · linarith [le_abs_self u.2, le_abs_self v.2]
  · linarith [neg_le_abs u.2, neg_le_abs v.2]

theorem same_current {H G : Pt → ℝ} {U V : Pt → Pt} {m : ℝ}
    (h : Minimizer F H U m) (g : Minimizer F G V m)
    (bd : ∀ p : Pt, p.2 ≤ 0 → G p = H p) :
    ∀ᵐ p ∂μ.restrict strip, 1/4 - A (U p) = 1/4 - A (V p) := by
  have midA := h.adm.midpoint g.adm
  have midP : Patch.Increment (fun p => (H p + G p)/2) m := by
    intro p
    dsimp only
    rw [h.period, g.period]
    ring
  have midI := finite_compare density h.finite g.finite midA (fun p => by
    linarith [cost_mid F_convex (h.adm.mem p) (g.adm.mem p),
      (F_bounds (h.adm.mem p)).1, (F_bounds (g.adm.mem p)).1])
  have lo := h.optimal _ _ midA midP midI (fun p hp => by rw [bd p hp]; ring)
  have hi := g.optimal _ _ h.adm h.period h.finite (fun p hp => (bd p hp).symm)
  have a := contact F_convex curvature (ae_of_all (μ.restrict strip)
    (fun p => And.intro (h.adm.mem p) (g.adm.mem p))) h.finite g.finite midI (by
      unfold value at lo hi
      linarith)
  exact a.mono fun p hp => congrArg (fun z : ℝ => 1/4-z)
    (same_lift (h.adm.mem p) (g.adm.mem p) hp)

open PlaneClass (energy cost)
open Fast (observedQ)

/-- A same-bottom comparison for every finite strip. -/
theorem same_probe {f : ℝ → ℝ} {U V : Pt → ℝ} (s : Solved f U) (v : Solved f V)
    (t : ℝ) :
    energy observedQ (ScalarGrid.box t) U = energy observedQ (ScalarGrid.box t) V := by
  have a := same_current s.minimizer v.minimizer (fun p hp =>
    (v.bottom p.1 p.2 hp).trans (s.bottom p.1 p.2 hp).symm)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict a),
    ae_restrict_mem (ScalarGrid.box_meas _), ae_restrict_of_ae (avoid_level 0),
    ae_restrict_of_ae s.gradient, ae_restrict_of_ae v.gradient] with p ha hp ne su sv
  have pos := lt_of_le_of_ne hp.2.1 ne.symm
  simp only [PlaneClass.cost, Function.comp_apply]
  rw [su pos, sv pos]
  exact ha ⟨⟨hp.1.1, hp.1.2.le⟩,pos⟩

theorem nonpositive {f : ℝ → ℝ} {U : Pt → ℝ} (s : Solved f U)
    (he : ThermodynamicLimit.sIh ≤ ThermodynamicLimit.sIc) {i : ℕ} (o : Odd i) :
    StripFlux.total A (field U) (1/(i:ℝ)) ≤ 0 := by
  obtain ⟨V,v,h⟩ := DimerPlane.obtain_solution he s.toCandidate o
  rw [s.observation, same_probe s v]
  exact h

#print axioms same_current
#print axioms same_probe
#print axioms nonpositive
end
end DiamondDimerizationEntropy.ShortCurrent
