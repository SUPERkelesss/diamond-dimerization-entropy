module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastSeparation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastLift

/-! Compact separation turns uniqueness of the optimal lift into a uniform linear bound for the transverse error. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {U : P → ℝ} {b j y : ℝ}

theorem separate {f z : Tilt → ℝ} (cf : ContinuousOn f domain) (cz : Continuous z)
    (p : ∀ a ∈ domain, 0 ≤ f a) (e : ∀ a ∈ domain, f a ≤ 0 → z a = 0)
    (he : 0 < ε) : ∃ c > 0, ∀ a ∈ domain, c*(z a-ε) ≤ f a := by
  let K := domain ∩ {a | ε ≤ z a}
  have k : IsCompact K := PairGraph.compact_domain.inter_right
    (isClosed_le continuous_const cz)
  by_cases j : K.Nonempty
  · obtain ⟨x,hx,m⟩ := k.exists_isMinOn j (cf.mono Set.inter_subset_left)
    obtain ⟨y,hy,u⟩ := k.exists_isMaxOn j cz.continuousOn
    have b : 0 < f x := by
      by_contra! l
      exact he.not_ge ((show ε ≤ z x from hx.2).trans_eq (e x hx.1 l))
    have v : 0 < z y := he.trans_le hy.2
    refine ⟨f x/z y,by positivity,?_⟩
    intro a ha
    rcases le_total (z a) ε with l|l
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr l)).trans (p a ha)
    have t : a ∈ K := ⟨ha,l⟩
    calc f x/z y*(z a-ε)
      _ ≤ f x/z y*z y := mul_le_mul_of_nonneg_left ((sub_le_self _ he.le).trans (u t))
        (by positivity)
      _ = f x := div_mul_cancel₀ _ v.ne'
      _ ≤ f a := m t
  refine ⟨1,one_pos,fun a ha => ?_⟩
  have l : z a < ε := lt_of_not_ge fun t => j ⟨a,ha,t⟩
  exact (one_mul _).trans_le ((sub_nonpos.mpr l.le).trans (p a ha))

def Controls (ε c : ℝ) :=
  ∀ a ∈ domain, F (projection a) + c*(observedQ (projection a) - direction a - ε)
    ≤ charge a

theorem separation (he : 0 < ε) :
    ∃ c > 0, Controls ε c := by
  have cp : Continuous projection := by unfold projection; fun_prop
  have cp' : Continuous direction := by unfold direction; fun_prop
  have cf : ContinuousOn (fun a => charge a-F (projection a)) domain :=
    (continuousOn_const.sub PairGraph.entropy_continuous).sub
      (F_continuous.comp cp).continuousOn
  have cz : Continuous (fun a => observedQ (projection a)-direction a) :=
    ((observed_cont).comp cp).sub cp'
  obtain ⟨c,p,h⟩ := separate cf cz (fun _ a => sub_nonneg.mpr (charge_least a))
    (fun _ ha q => sub_eq_zero.mpr (at_least ha (sub_nonpos.mp q))) he
  exact ⟨c,p,fun a ha => by linarith only [h a ha]⟩

end
end DiamondDimerizationEntropy.Fast
