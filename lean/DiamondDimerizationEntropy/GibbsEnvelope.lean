module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsEnvelope.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsRecovery
public import DiamondDimerizationEntropy.GibbsContinuum
import Mathlib.Algebra.BigOperators.Field

/-! The upper side of the local principle. A supporting price chosen
after the mean current is known suffices. The block size is uniform,
including for means on the boundary of the feasible polytope. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology
noncomputable section

theorem price_cover {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ a ∈ domain, ∃ h, pressure d h - work h a ≤ entropy a + ε := by
  by_contra hn
  have fail : ∀ n : ℕ, ∃ d ≥ n, ∃ a ∈ domain, ∀ h, entropy a + ε < pressure d h - work h a := by
    intro n
    by_contra! h
    exact hn ((eventually_ge_atTop n).mono h)
  choose d hd a ha bad using fail
  obtain ⟨b,hb,N,hN,lim⟩ := compact_domain.tendsto_subseq ha
  have grow : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have es := (entropy_continuous b hb).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall (fun n => ha (N n))⟩)
  have contra : entropy b + ε ≤ entropy b := by
    refine le_entropy (fun h => ?_)
    exact le_of_tendsto_of_tendsto' (es.add_const ε)
      (((pressure_limit h).comp (grow.comp hN.tendsto_atTop)).sub
        (work_limit tendsto_const_nhds lim)) (fun n => (bad (N n) h).le)
  linarith

variable {d : ℕ}

def blockMean (F : LocalField diamond (cube 0 d)) : Tilt := fun i =>
  (∑ x : ↥(cube 0 d), F (fromCell diamond (cube 0 d) x i)) / vol d

theorem FeasibleBlock.mean_mem {F : LocalField diamond (cube 0 d)}
    (hf : FeasibleBlock F) : blockMean F ∈ domain := by
  have sum (x : ↥(cube 0 d)) :
      ∑ i, F (fromCell diamond (cube 0 d) x i) = 1 := by
    let G := fun e : Wire => if h : e ∈ edges diamond (cube 0 d) then F ⟨e,h⟩ else 0
    have eq : restrictFlow diamond (cube 0 d) G = F := by
      funext e
      simp only [restrictFlow,G,dite_eq_left e.property]
    have fr : FeasibleBlock (restrictFlow diamond (cube 0 d) G) := by rwa [eq]
    have z := ((feasible_iff.mp fr).2 x.val x.property).1
    conv_lhs => rw [← eq]
    exact z
  constructor
  · intro i
    refine ⟨div_nonneg (sum_nonneg fun x _ => hf.1 _) (vol_pos d).le,?_⟩
    rw [blockMean,div_le_iff₀ (vol_pos d),one_mul]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun x _ => hf.2.1 _)).trans_eq ?_
    simp [vol]
  unfold blockMean
  rw [← sum_div,sum_comm]
  simp only [sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (vol_pos d).ne'

theorem mean_price (h : Tilt) (F : LocalField diamond (cube 0 d)) :
    uniformPrice d h F = vol d * work h (blockMean F) := by
  change (∑ x : ↥(cube 0 d), ∑ i, h i * F (fromCell diamond (cube 0 d) x i)) = _
  rw [sum_comm,work,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,blockMean,mul_left_comm,mul_div_cancel₀ _ (vol_pos d).ne']

theorem log_uniform (d : ℕ) (h : Tilt) :
    logBlock (uniformPrice d h) = vol d * pressure d h := by
  simp only [logBlock,uniform_eval,pressure,freeLog,part,mul_div_cancel₀ _ (vol_pos d).ne']

theorem uniform_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ F : LocalField diamond (cube 0 d), FeasibleBlock F →
      ∃ L : Price diamond (cube 0 d),
        logBlock L ≤ vol d * (entropy (blockMean F) + ε) + L F := by
  filter_upwards [price_cover he] with d hd
  intro F hf
  obtain ⟨h,le⟩ := hd _ hf.mean_mem
  refine ⟨uniformPrice d h,?_⟩
  rw [log_uniform,mean_price,← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp le) (vol_pos d).le

end
end DiamondDimerizationEntropy.PairGraph
