module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastVertical.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastLayer

/-! The integrated linear support term cancels exactly. The uniform separation of the diamond minimum then bounds the normal trace of a scalar layer. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

def Stable (g : ℝ) := ∀ u > 0, ∃ d > 0, ∀ B : ℝ, |B| < 1/4 →
  ∀ ξ, DiamondBackground.Supports B g ξ → ∀ a ∈ domain,
    |a 3 - 1/4 - B| ≤ u + DiamondBackground.excess B g ξ a / d

theorem stable_near : ∀ᶠ g in 𝓝 (0:ℝ), Stable g := by
  obtain ⟨v,p,c⟩ := DiamondBackground.vertical_control
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with g h
  have e : |g| < v := by simpa [Metric.mem_ball, Real.dist_eq] using h
  intro u hu
  obtain ⟨d,b,s⟩ := c u hu
  exact ⟨d,b,fun B hb => s B hb.le g e⟩

def up (_ : ℕ) := true

omit [NeZero N] in
theorem supported (V : Flow (ZMod N)) (B g ξ : ℝ) (k : ℕ) (x : ZMod N) :
    DiamondBackground.excess B g ξ (V.row up k x) =
      atCost V up g k x - floorCost true B g + (g/3-ξ)*(V.b (k+1) x-B) := by
  simp [DiamondBackground.excess,atCost,charge,floorCost,Flow.row,marks,up]
  ring

theorem mean_supported (v : Scalar up t B V) (hk : k < t) (g ξ : ℝ) :
    (𝔼 x, DiamondBackground.excess B g ξ (V.row up k x)) = layer V up k B g := by
  simp only [supported,expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const,
    v.mass hk,sub_self,mul_zero,add_zero,layer,up]

def spread (f : ZMod N → ℝ) (B : ℝ) := 𝔼 x, |f x-B|

theorem vertical (g' : Stable g) {u : ℝ} (hu : 0 < u) :
    ∃ d > 0, ∀ {N : ℕ} [NeZero N] {t : ℕ} {B : ℝ} {V : Flow (ZMod N)},
      |B| < 1/4 → Scalar up t B V → ∀ k < t, spread (V.b (k+1)) B ≤
        u + layer V up k B g / d := by
  obtain ⟨d,p,a⟩ := g' u hu
  refine ⟨d,p,?_⟩
  intro N inst t B V hb v k hk
  obtain ⟨ξ,b⟩ := DiamondBackground.support_exists hb g
  have e := expect_le_expect (s := univ) (fun x _ => a B hb ξ b _ (v.free.ok k hk x))
  rw [expect_add_distrib,Fintype.expect_const,← expect_div,mean_supported v hk] at e
  change (𝔼 x, |1/4 + V.b (k+1) x - 1/4 - B|) ≤ _ at e
  simpa only [spread,add_sub_cancel_left] using e

end
end DiamondDimerizationEntropy.Fast
