module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastStrict.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastLayer

/-! Mixing with the exact background makes a sealed scalar competitor strict without increasing its excess, independently of the height. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

omit [NeZero N] in
theorem no_margin (u : Free 1 0 1 σ t V) : Slack V σ t 0 :=
  ⟨fun x => by rw [sub_zero]; exact u.base x,fun k hk x i => by
    rw [sub_zero]; exact centered (u.ok k hk x) i⟩

theorem strengthen (v : Scalar σ t B V) (top : ∀ x, V.b t x = B)
    (p : Trial σ t B h W) (hr : 0 ≤ r) (l : r ≤ 1) :
    Trial σ t B (r*h) (blend r V W) := by
  have s := no_margin v.free
  refine ⟨⟨?_,blend_ok v.free.ok p.free.ok hr l,blend_base v.free.base p.free.base hr l⟩,
    fun x => ?_,⟨fun x => ?_,fun k hk x i => ?_⟩⟩
  · intro k hk x
    simp only [blend,chord,v.free.div k hk,p.free.div k hk,diff]
    ring
  · simp only [blend,chord,top,p.top]
    ring
  · simpa only [mul_zero,zero_add,blend,chord] using mean_slack (s.base x) (p.slack.base x) hr l
  rw [row_blend]
  simpa only [mul_zero,zero_add] using mix_slack (s.row k hk x) (p.slack.row k hk x) hr l i

theorem improve_margin (v : Scalar σ t B V) (top : ∀ x, V.b t x = B)
    (a : Interior B g h) (k : Tame q D) (hr : 0 ≤ r) (l : r ≤ h) :
    ∃ W, Trial σ t B r W ∧ score q W σ t B g ≤ score q V σ t B g + D*(2*(r/h)) := by
  have f := a.trial N σ t
  have b := div_nonneg hr a.pos.le
  have s := div_le_one_of_le₀ l a.pos.le
  have y := strengthen v top f b s
  rw [div_mul_cancel₀ _ a.pos.ne'] at y
  have p := slice_mix v.free.ok f.free.ok b s N g
  rw [flat_cost] at p
  have z := k.close y.free.base (blend_near v.free.base f.free.base b)
  have c := mul_le_mul_of_nonneg_left (v.lower g) b
  refine ⟨_,y,?_⟩
  unfold Localize.score excess
  linarith only [c,p,z]

theorem margin_room (D : ℝ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ h ∧ D*(2*(r/h)) ≤ ε := by
  have l : Tendsto (fun r => D*(2*(r/h))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ))
      (𝓝 0)).div_const h).const_mul 2).const_mul D)
  filter_upwards [(eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds,
    l.eventually (gt_mem_nhds he)] with r p c using ⟨p.le,le_of_lt c⟩

end
end DiamondDimerizationEntropy.Fast
