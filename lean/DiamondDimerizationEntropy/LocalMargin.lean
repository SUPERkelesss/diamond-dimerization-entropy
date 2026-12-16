module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalMargin.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalReplace

/-! Slack is affine under blending. A displacement of the vertical
coordinate by a small fraction of this slack costs at most the same
fraction of the full entropy range. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} {U V : Flow G} {σ : ℕ → Bool} {T : ℕ}
  {α β r ε : ℝ}

structure Slack (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (α : ℝ) : Prop where
  base : ∀ p, |U.b 0 p| ≤ 1-α
  row : U.Margin σ T α

theorem Slack.scale [AddCommGroup G] {x y : G} (a : Free x y 1 σ T U)
    (hr : r ≤ 1) (hr' : 0 ≤ r) : Slack (U.scale (1-r)) σ T (r/4) := by
  refine ⟨fun p => ?_,a.ok.scale hr hr'⟩
  rw [Flow.scale,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)]
  exact (mul_le_mul_of_nonneg_left (a.base p) (sub_nonneg.mpr hr)).trans (by linarith)

theorem mean_slack {a b D : ℝ} (ha : |a| ≤ D-α) (hb : |b| ≤ D-β)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    |(1-r)*a + r*b| ≤ D-((1-r)*α + r*β) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hr')]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr'))
    (mul_le_mul_of_nonneg_left hb hr)).trans_eq (by ring)

theorem mix_slack {a b : Tilt} (ha : ∀ i, |a i-1/2| ≤ 1/2-α)
    (hb : ∀ i, |b i-1/2| ≤ 1/2-β) (hr : 0 ≤ r) (hr' : r ≤ 1) (i) :
    |PairGraph.mix (1-r) r a b i - 1/2| ≤ 1/2-((1-r)*α + r*β) := by
  rw [show PairGraph.mix (1-r) r a b i - 1/2 =
    (1-r)*(a i-1/2)+r*(b i-1/2) by rw [PairGraph.mix]; ring]
  exact mean_slack (ha i) (hb i) hr hr'

theorem adjust {s : Bool} {b j q e : ℝ}
    (h : ∀ i, |marks s b j q i - 1/2| ≤ 1/2-α)
    (ha : 0 ≤ α) (hp : 0 < ε) (he : ε ≤ 1) (err : 2*|e| ≤ ε*α) :
    marks s (b+e) j q ∈ domain ∧ cost s (b+e) j q ≤ cost s b j q + ε*bulkP 0 := by
  have m := central h ha
  have k : |b+e/ε-b| ≤ α/2 := by
    rw [add_sub_cancel_left,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [err]
  have g : marks s (b+e/ε) j q ∈ domain := by
    apply central (δ := 0) _ le_rfl
    intro i
    have z (x : ℝ) : |x-x| ≤ α/2 := by rw [sub_self,abs_zero]; positivity
    refine (abs_sub_le _ (marks s b j q i) _).trans ?_
    linarith only [marks_near (s := s) k (z j) (z q) i,h i]
  have eq : marks s (b+e) j q = PairGraph.mix (1-ε) ε (marks s b j q) (marks s (b+e/ε) j q) := by
    rw [← marks_mix]
    congr 1 <;> field_simp <;> ring
  refine ⟨by rw [eq]; exact PairGraph.mix_mem m g (sub_nonneg.mpr he) hp.le (by ring),?_⟩
  rw [cost,eq]
  apply (charge_mix m g hp.le he).trans
  unfold cost
  linarith only [mul_nonneg hp.le (charge_bounds m).1,
    mul_le_mul_of_nonneg_left (charge_bounds g).2 hp.le]

end
end DiamondDimerizationEntropy.Localize
