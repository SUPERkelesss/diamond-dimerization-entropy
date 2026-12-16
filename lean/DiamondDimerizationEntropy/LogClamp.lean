module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogClamp.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogMin
import Mathlib.Tactic.Linarith

/-! A compact gradient test obtained by clipping the reference height to a closed tube. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogClamp
open Set MeasureTheory LogGeometry SlabIntegral Filter Topology
noncomputable section

variable {U V : P → ℝ} {d e : LogGeometry.Field} {ε : ℝ} {K : Set P}

theorem add_const (he : IsGradient V e) (c : ℝ) :
    IsGradient (fun x => V x + c) e := by
  filter_upwards [he] with x hx
  exact ⟨hx.1.add_const c, hx.2.add_const c⟩

private theorem clipped (lU : LocallyLipschitz U) (lV : LocallyLipschitz V)
    (md : Measurable d) (me : Measurable e) (hd : IsGradient U d) (he : IsGradient V e)
    (hε : 0 ≤ ε) :
    let z := fun x => if ε < |V x - U x| then e x - d x else 0
    Measurable z ∧ ∃ W, (∀ x, |V x - U x| ≤ ε → W x = 0) ∧
      LocallyLipschitz W ∧ IsGradient W z := by
  obtain ⟨l₁,h₁⟩ := LogMin.minimum lU (lV.add (LocallyLipschitz.const ε)) hd
    (add_const he ε)
  obtain ⟨l₂,h₂⟩ := LogMin.maximum l₁ (lV.add (LocallyLipschitz.const (-ε))) h₁
    (add_const he (-ε))
  have hm : MeasurableSet {x | ε < |V x - U x|} :=
    measurableSet_lt measurable_const (lV.continuous.sub lU.continuous).abs.measurable
  refine ⟨Measurable.ite hm (me.sub md) measurable_const,_,?_,l₂.sub lU,?_⟩
  · intro x h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    change max (min (U x) (V x + ε)) (V x + -ε) - U x = 0
    rw [min_eq_left (by linarith : U x ≤ V x + ε),
      max_eq_left (by linarith : V x + -ε ≤ U x), sub_self]
  · have h := LogMin.sub h₂ hd
    refine Eq.mp (congrArg (IsGradient _) ?_) h
    funext x
    simp only [Pi.sub_apply]
    by_cases ha : U x ≤ V x + ε
    · rw [min_eq_left ha, ite_eq_left ha]
      by_cases hb : V x + -ε ≤ U x
      · rw [ite_eq_left hb, ite_eq_right (not_lt.mpr (abs_le.mpr
          ⟨by linarith,by linarith⟩ : |V x - U x| ≤ ε)), sub_self]
      · rw [ite_eq_right hb, ite_eq_left (by linarith [le_abs_self (V x - U x)] :
          ε < |V x - U x|)]
    · rw [min_eq_right (le_of_not_ge ha), ite_eq_right ha,
        ite_eq_left (by linarith : V x + -ε ≤ V x + ε),
        ite_eq_left (by linarith [neg_le_abs (V x - U x)] : ε < |V x - U x|)]

theorem compact (lU : LocallyLipschitz U) (lV : LocallyLipschitz V)
    (md : Measurable d) (me : Measurable e) (hd : IsGradient U d) (he : IsGradient V e)
    (hε : 0 ≤ ε) (hK : IsCompact K) (hsub : {x | ε < |V x - U x|} ⊆ K) :
    (fun x => if ε < |V x - U x| then e x - d x else 0) ∈ compactTests := by
  obtain ⟨mz,W,hw,lw,dw⟩ := clipped lU lV md me hd he hε
  refine ⟨mz,W,?_,lw,dw⟩
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  exact fun x hx => hsub (show ε < |V x - U x| from lt_of_not_ge fun h => hx (hw x h))

private theorem local_lip {W : P → ℝ} {x : P} (lw : LocallyLipschitz W)
    (he : U =ᶠ[𝓝 x] W) : ∃ C, ∃ t ∈ 𝓝 x, LipschitzOnWith C U t := by
  obtain ⟨C,t,ht,hl⟩ := lw x
  refine ⟨C,t ∩ {y | U y = W y}, inter_mem ht he, ?_⟩
  intro y hy z hz
  rw [show U y = W y from hy.2, show U z = W z from hz.2]
  exact hl hy.1 hz.1

def TestOn (K : Set P) (z : LogGeometry.Field) : Prop :=
  Measurable z ∧ ∃ W, Function.support W ⊆ K ∧ LocallyLipschitz W ∧ IsGradient W z

theorem onSet (lU : LocallyLipschitz U) (lV : LocallyLipschitz V)
    (md : Measurable d) (me : Measurable e) (hd : IsGradient U d) (he : IsGradient V e)
    (hε : 0 ≤ ε) (K : Set P) (hK : IsCompact K)
    (hbd : ∀ x ∈ frontier K, ∀ᶠ y in 𝓝 x, |V y - U y| ≤ ε) :
    TestOn K (K.indicator (fun x => if ε < |V x - U x| then e x - d x else 0)) := by
  obtain ⟨mz,W,hw,lw,dw⟩ := clipped lU lV md me hd he hε
  have hin (x : P) (hx : x ∈ K) : K.indicator W =ᶠ[𝓝 x] W := by
    by_cases hi : x ∈ interior K
    · filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy using indicator_of_mem hy _
    · filter_upwards [hbd x ⟨subset_closure hx,hi⟩] with y hy
      by_cases h : y ∈ K
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h, hw y hy]
  have hout (x : P) (hx : x ∉ K) : K.indicator W =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using indicator_of_notMem hy _
  refine ⟨mz.indicator hK.measurableSet,K.indicator W,?_,?_,?_⟩
  · exact fun x hx => by_contra fun h => hx (indicator_of_notMem h _)
  · intro x
    by_cases hx : x ∈ K
    · exact local_lip lw (hin x hx)
    · exact local_lip (LocallyLipschitz.const _) (hout x hx)
  · filter_upwards [dw] with x h
    have tx : Tendsto (fun s => (s,x.2)) (𝓝 x.1) (𝓝 x) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have ty : Tendsto (fun l => (x.1,l)) (𝓝 x.2) (𝓝 x) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact ⟨h.1.congr_of_eventuallyEq ((hin x hx).comp_tendsto tx),
        h.2.congr_of_eventuallyEq ((hin x hx).comp_tendsto ty)⟩
    · rw [indicator_of_notMem hx]
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
      exact ⟨(hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ((hout x hx).comp_tendsto tx),
        (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ((hout x hx).comp_tendsto ty)⟩

theorem compact_on (lU : LocallyLipschitz U) (lV : LocallyLipschitz V)
    (md : Measurable d) (me : Measurable e) (hd : IsGradient U d) (he : IsGradient V e)
    (hε : 0 ≤ ε) (K : Set P) (hK : IsCompact K)
    (hbd : ∀ x ∈ frontier K, ∀ᶠ y in 𝓝 x, |V y - U y| ≤ ε) :
    K.indicator (fun x => if ε < |V x - U x| then e x - d x else 0) ∈ compactTests := by
  obtain ⟨m,W,hs,hl,hg⟩ := onSet lU lV md me hd he hε K hK hbd
  exact ⟨m,W,HasCompactSupport.of_support_subset_isCompact hK hs,hl,hg⟩

end
end DiamondDimerizationEntropy.LogClamp
