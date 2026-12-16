module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsInterior.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsGauge
public import DiamondDimerizationEntropy.GibbsContinuum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset

theorem interior_contact {a : Tilt} (ha : a ∈ domain)
    (h : ∀ i, 0 < a i ∧ a i < 1) : ∃ k, a ∈ contacts k := by
  let gap := fun i => min (a i) (1-a i)
  obtain ⟨j,_,hj⟩ := exists_min_image univ gap univ_nonempty
  have hd : 0 < gap j := lt_min (h j).1 (sub_pos.mpr (h j).2)
  have bound (i : Fin 4) : gap j ≤ a i ∧ a i + gap j ≤ 1 := by
    obtain ⟨lo,hi⟩ := le_min_iff.mp (hj i (mem_univ _))
    exact ⟨lo,by linarith only [hi]⟩
  let F := fun k => bulkP k - work k a
  let R := F 0 / gap j
  have hr : 0 ≤ R := div_nonneg (sub_nonneg.mpr (support_zero 0 a ha)) hd.le
  let K : Set Tilt := Set.univ.pi (fun _ => Set.Icc (-R) R)
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hz : (0 : Tilt) ∈ K := fun _ _ => ⟨neg_nonpos.mpr hr,hr⟩
  have cont : Continuous F := continuous_bulkP.sub (by unfold work; fun_prop)
  obtain ⟨k,_,minK⟩ := hk.exists_isMinOn ⟨0,hz⟩ cont.continuousOn
  have minAll (v : Tilt) : F k ≤ F v := by
    rcases le_total (F 0) (F v) with high|low
    · exact (minK hz).trans high
    have norm : normalizeTilt v ∈ K := by
      intro i _
      apply abs_le.mp
      rw [le_div_iff₀ hd,mul_comm]
      exact (gauge_bound v a ha hd bound i).trans low
    exact (minK norm).trans_eq (gauge v a ha)
  refine ⟨k,(contact_iff ha).mpr ?_⟩
  exact eq_sub_iff_add_eq.mp (le_antisymm (entropy_le ha k) (le_entropy minAll))

end DiamondDimerizationEntropy.PairGraph
