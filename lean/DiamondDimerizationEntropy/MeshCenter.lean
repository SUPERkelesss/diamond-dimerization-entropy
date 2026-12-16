module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshCenter.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshEventual

/-! Small energy forces a small normal current. Conversely a
uniformly small triple has arbitrarily small cost for either sign.
The constants do not depend on the torus or the depth. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset Filter Topology
open PairGraph (Tilt domain bulkP entropy)
noncomputable section

theorem zero_of_charge {a : Tilt} (ha : a ∈ domain) (e : charge a = 0) :
    a = fun _ => 1/4 := by
  have y := (sub_eq_zero.mp e).symm
  apply PairGraph.contact_unique (h := 0)
  · rw [PairGraph.contact_iff ha]
    simp [PairGraph.work,y]
  rw [PairGraph.contact_iff center_mem,PairGraph.entropy_center]
  simp [PairGraph.work]

theorem small_energy {η : ℝ} (he : 0 < η) :
    ∃ D > 0, ∀ a ∈ domain, |B a| ≤ η+D*charge a := by
  let V := domain ∩ {a : Tilt | η ≤ |B a|}
  have c : Continuous (fun a : Tilt => |B a|) := by unfold B; fun_prop
  have m : IsCompact V := PairGraph.compact_domain.inter_right (isClosed_le continuous_const c)
  have k : ContinuousOn charge V :=
    continuousOn_const.sub (PairGraph.entropy_continuous.mono fun _ h => h.1)
  by_cases h : V.Nonempty
  · obtain ⟨x,hx,lo⟩ := m.exists_isMinOn h k
    have p : 0 < charge x := by
      refine lt_of_le_of_ne (charge_bounds hx.1).1 ?_
      intro e
      have f : η ≤ |B x| := hx.2
      rw [zero_of_charge hx.1 e.symm,B,sub_self,abs_zero] at f
      exact he.not_ge f
    refine ⟨(charge x)⁻¹,by positivity,fun a ha => ?_⟩
    rcases le_total η |B a| with l|l
    · have t := lo (show a ∈ V from ⟨ha,l⟩)
      have r : 1 ≤ (charge x)⁻¹*charge a := (one_le_inv_mul₀ p).mpr t
      have u := ha.1 3
      rw [B,abs_le]; constructor <;> linarith
    exact l.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (charge_bounds ha).1))
  refine ⟨1,one_pos,fun a ha => ?_⟩
  have b : |B a| < η := lt_of_not_ge fun l => h ⟨a,ha,l⟩
  exact b.le.trans (le_add_of_nonneg_right (mul_nonneg zero_le_one (charge_bounds ha).1))

theorem small_cost {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∀ s : Bool, ∀ b j q : ℝ, |b| ≤ η → |j| ≤ η → |q| ≤ η →
      marks s b j q ∈ domain ∧ cost s b j q ≤ δ := by
  obtain ⟨r,hr,hr',hh⟩ := small_factor (bulkP 0) hd
  refine ⟨(1-r/2)*(r/16),mul_pos (by linarith) (by positivity),?_⟩
  intro s b j q hb hj hq
  have p : 0 < 1-r/2 := by linarith
  have h {u : ℝ} (hu : |u| ≤ (1-r/2)*(r/16)) : |u/(1-r/2)-0| ≤ r/16 := by
    rw [sub_zero,abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm]
    exact hu
  have m (i) : |marks s (b/(1-r/2)) (j/(1-r/2)) (q/(1-r/2)) i-1/4| ≤ r/2/4 := by
    have u := marks_near (s := s) (h hb) (h hj) (h hq) i
    rw [zero_marks] at u
    exact u.trans_eq (by ring)
  have e := recover_marks center_mem (half_pos hr) (by linarith) m
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne',charge,
    PairGraph.entropy_center,sub_self,zero_add] at e
  exact ⟨e.1,e.2.trans (by linarith only [hd,hh])⟩

end
end DiamondDimerizationEntropy.Mesh
