module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneCylinder.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlanePeriod

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section
variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}
variable {w d : ℝ} {f g : ℝ → ℝ}

def flatten (U : P → ℝ) (p : P) := U (p.1,max p.2 0)

theorem Lip.flatten (h : Lip a b U) (hb : 0 ≤ b) : Lip a b (PlaneClass.flatten U) :=
  ⟨fun _ _ _ => h.x _ _ _,fun _ _ _ => (h.z _ _ _).trans
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hb)⟩

theorem slope_eq_of_nhds {p : P} (h : U =ᶠ[𝓝 p] V) :
    PlaneGradient.slope U p = PlaneGradient.slope V p := by
  have hx : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hz : Tendsto (fun t => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact Prod.ext (h.comp_tendsto hx).deriv_eq (congrArg Neg.neg (h.comp_tendsto hz).deriv_eq)

theorem cost_flatten (L U : P → ℝ) {p : P} (hp : 0 < p.2) :
    cost L (flatten U) p = cost L U p := by
  apply congrArg L
  apply slope_eq_of_nhds
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  exact congrArg U (Prod.ext rfl (max_eq_left (le_of_lt hx)))

end
end DiamondDimerizationEntropy.PlaneClass
