module

public import DiamondDimerizationEntropy.InsertedBottom

/-!
# The corner test, from the original sawtooth to a sign contradiction

The inputs include finite-scale variational data for the original
sawtooth and existence of minimizing heights with the modified trace.
The theorem chooses the two scales. In particular no homogeneous fan,
comparison-plane inequality, or mean of a derivative on a shrinking
strip is assumed.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Insertion
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner
open Patch StripFlux
noncomputable section

structure Solution (F : Pt → ℝ) (ρ : ℝ) (G : Pt → ℝ) (V : Pt → Pt) : Prop where
  globalMin : Minimizer F G V (1/4)
  trace : Bottom G (modified ρ)
  field : Field G V
  rectangle : Minimum (-4*ρ) (4*ρ) ρ G V F

theorem corner_test {F H A : Pt → ℝ} {U : Pt → Pt} {D : ℝ}
    (hD : 0 ≤ D) (cost : AngularDomination.Cost F D)
    (nn : ∀ v ∈ triangle, 0 ≤ F v) (curv : Curvature F)
    (lift : Lift A)
    (orig : Minimizer F H U (1/4)) (bh : Bottom H saw)
    (dat : CornerLimit.Data (fun x z => H (x,z)) F)
    (exist : ∀ ρ : ℝ, 0 < ρ → 4*ρ < 1/4 → ∃ G V, Solution F ρ G V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ < δ ∧ ∃ G V, Solution F ρ G V ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ ρ ∧ 0 < total A V t ∧ ¬ FlipData t (total A V t) := by
  obtain ⟨r,hr,hc⟩ := dat.boundary
  have hp : 0 < min r (min δ (1/4)) := by positivity
  obtain ⟨ρ,hρ,hsmall,top⟩ := CornerLimit.small_barrier dat hD cost curv.offSides hp
  obtain ⟨hr',hδ',hsize⟩ := (show 4*ρ < r ∧ 4*ρ < δ ∧ 4*ρ < 1/4 by
    simpa only [lt_min_iff] using hsmall)
  have sides (x : ℝ) (hx : |x| ≤ 4*ρ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) ρ) :
      H (x,z) ≤ min x 0 := by
    obtain ⟨he,hb⟩ := hc x (hx.trans_lt hr')
    exact (hb z hz.1 (by linarith [hz.2])).2.trans_eq he
  obtain ⟨G,V,sol⟩ := exist ρ hρ hsize
  have d : Density F := ⟨nn,cost.continuous.continuousOn,cost.convex,curv⟩
  have i := inserted d hρ hsize orig bh sol.globalMin sol.trace sol.field sol.rectangle top sides
  obtain ⟨t,ht,htr,hq⟩ := positive lift sol.field i
  refine ⟨ρ,hρ,hδ',G,V,sol,t,ht,htr,hq,?_⟩
  rintro ⟨g,Q,d,r,a,b,hg,hflip,hopt,htrial,hr,hQ⟩
  exact hq.not_ge (Corner.flip_limit ht.le g Q d r a b hg hflip hopt htrial hr hQ)

end
end DiamondDimerizationEntropy.Insertion
