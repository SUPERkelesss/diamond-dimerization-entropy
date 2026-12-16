module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridIntegral.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridConsistency

/-! Dominated convergence on a fixed slab works for continuous costs and for the transverse response, with no convexity requirement. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {K l t : ℕ → ℕ} [∀ n, NeZero (K n)] [∀ n, NeZero (l n)]
  {a b s : ℝ} {U : P → ℝ} {V : ℕ → P → ℝ} {L : P → ℝ}

def action (K t : ℕ) (L : P → ℝ) (D : ℕ → ℕ → P) :=
  total K t (fun i k => L (D i k))

def price (K t : ℕ) (L : P → ℝ) (V : P → ℝ) := action K t L (stencil K V)

theorem field_limit {D : ℕ → ℕ → ℕ → P} (c : Continuous L)
    (cut : ∀ᶠ n in atTop, coord (K n) (t n) = s)
    (bd : ∀ n i k, D n i k ∈ AngularDomination.rect a b)
    (lim : ∀ᵐ p ∂μ.restrict (box s), Tendsto (fun n => block (K n) (D n) p)
      atTop (𝓝 (PlaneGradient.slope U p))) :
    Tendsto (fun n => action (K n) (t n) L (D n)) atTop (𝓝 (energy L (box s) U)) := by
  let F (n : ℕ) := block (K n) (fun i k => L (D n i k))
  obtain ⟨C,hC⟩ := (LogLocal.compact_rect a b).exists_bound_of_continuousOn c.continuousOn
  have d : Tendsto (fun n => ∫ p in box s, F n p ∂μ) atTop (𝓝 (energy L (box s) U)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (block_meas _ _).aestronglyMeasurable) (integrableOn_const (box_finite s).ne)
      (fun n => .of_forall fun p => hC _ (bd n _ _)) ?_
    filter_upwards [lim] with p h
    exact (c.tendsto _).comp h
  apply d.congr'
  filter_upwards [cut] with n e
  rw [← e]
  exact box_integral _ _ _

theorem avg_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Continuous L)
    (u : Lip a b U) (v : ∀ n, Lip a b (V n)) (hK : Tendsto K atTop atTop)
    (cut : ∀ᶠ n in atTop, coord (K n) (t n) = s)
    (err : ∀ᶠ n in atTop, Close (K n) s (V n) U) :
    Tendsto (fun n => action (K n) (t n) L (avg (K n) (l n) (V n))) atTop
      (𝓝 (energy L (box s) U)) := by
  apply field_limit c cut (fun n i k => pair_mem (v n) i k)
  filter_upwards [ae_restrict_mem (box_meas s),ae_restrict_of_ae
    (LogMin.ae_diff (u.loc ha hb))] with p hp d
  exact point_limit hK (cut.mono fun n e => ⟨_,e⟩) err hp d

theorem price_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Continuous L)
    (u : Lip a b U) (hK : Tendsto K atTop atTop)
    (cut : ∀ᶠ n in atTop, coord (K n) (t n) = s) :
    Tendsto (fun n => price (K n) (t n) L U) atTop (𝓝 (energy L (box s) U)) := by
  have err (n : ℕ) : Close (K n) s U U := by
    intro q _
    rw [sub_self,abs_zero]
    positivity
  simpa only [avg,pair_one,mul_one,price] using
    avg_limit (l := fun _ => 1) ha hb c u (fun _ => u) hK cut (.of_forall err)

end
end DiamondDimerizationEntropy.ScalarGrid
