module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalChoice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalTransfer

/-! Choosing the tolerances and penalty strength before the size or location of the good region is known. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {H : ℕ} {g r K α D ε δ ι : ℝ}

structure Plan (H : ℕ) (g D ε r K δ α ι : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/10
  k : 2 ≤ K
  margin : 16 ≤ K*r^2
  first : 0 < δ
  tiny : δ ≤ 1
  fix : 5*δ ≤ r^2
  strong : 0 < α
  force : D+ε/2 ≤ α*δ^2
  second : 0 < ι
  finer : ι ≤ δ
  outFee : chargeOut H g r K δ D ≤ ε/2
  inFee : chargeIn H g r K ι α D ≤ ε/4

theorem arbitrarily_small {F : ℝ → ℝ} (c : ContinuousAt F 0) {a b : ℝ}
    (e : F 0 < a) (p : 0 < b) : ∃ v > 0, v ≤ b ∧ F v ≤ a := by
  have l : ∀ᶠ v in 𝓝[>] (0:ℝ), F v < a :=
    (c.eventually (gt_mem_nhds e)).filter_mono nhdsWithin_le_nhds
  obtain ⟨v,h,hb,hv⟩ := (l.and ((eventually_lt_nhds p).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact ⟨v,hv,hb.le,h.le⟩

def fixed (H : ℕ) (g D : ℝ) := 4*H*bulkP 0 + 2*bill H g + 2*D

theorem make_plan (he : 0 < ε) (hd : 0 ≤ D) (hr : 0 < r) (hs : r ≤ 1/10)
    (h : r*fixed H g D ≤ ε/8) :
    ∃ K δ α ι, Plan H g D ε r K δ α ι := by
  let K := max 2 (16/r^2)
  have hk : 16 ≤ K*r^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have z : chargeOut H g r K 0 D < ε/2 := by
    unfold chargeOut tax toll
    unfold fixed at h
    linarith only [h,he]
  obtain ⟨δ,d,l,y⟩ := arbitrarily_small (F := fun t => chargeOut H g r K t D)
    (by unfold chargeOut tax toll; fun_prop) z (by positivity : 0 < min 1 (r^2/5))
  let α := (D+ε/2)/δ^2
  have p : 0 < α := by unfold α; positivity
  have q : chargeIn H g r K 0 α D < ε/4 := by
    unfold chargeIn tax toll miss
    unfold fixed at h
    linarith only [h,he,mul_nonneg hr.le hd]
  obtain ⟨ι,i,m,n⟩ := arbitrarily_small (F := fun t => chargeIn H g r K t α D)
    (by unfold chargeIn tax toll miss; fun_prop) q d
  exact ⟨K,δ,α,ι,hr,hs,le_max_left _ _,hk,d,(le_min_iff.mp l).1,
    by linarith only [(le_min_iff.mp l).2],p,by unfold α; rw [div_mul_cancel₀ _ (by positivity)],
    i,m,y,n⟩

theorem plans (H : ℕ) (g : ℝ) (he : 0 < ε) (hd : 0 ≤ D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ K δ α ι, Plan H g D ε r K δ α ι := by
  have l : Tendsto (fun r : ℝ => r*fixed H g D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (fixed H g D))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ) < 1/10 by norm_num)).filter_mono
    nhdsWithin_le_nhds,l.eventually (gt_mem_nhds (by positivity : 0 < ε/8))] with r a b c
  exact make_plan he hd a b.le (le_of_lt c)

end
end DiamondDimerizationEntropy.Localize
