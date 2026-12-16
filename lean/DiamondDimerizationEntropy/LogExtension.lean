module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogExtension.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogCoordinates

/-! Extend compactly supported variations by zero across the bottom
of the physical upper half-plane. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogExtension
open LogCoordinates LogGeometry Set Filter Topology
noncomputable section

def extend (W : P → ℝ) := upper.indicator (W ∘ fromPlane)

variable {W : P → ℝ} {K : Set P}

theorem support (hs : Function.support W ⊆ K) :
    Function.support (extend W) ⊆ toPlane '' K := by
  intro p hp
  by_cases hu : p ∈ upper
  · exact ⟨fromPlane p,hs (by simpa [Function.mem_support,extend,hu] using hp),to_from hu⟩
  · exact (hp (indicator_of_notMem hu _)).elim

@[simp] theorem extend_comp (W : P → ℝ) : extend W ∘ toPlane = W := by
  funext x
  simp [extend,toPlane_mem]

theorem extend_lip (hk : IsCompact K) (hs : Function.support W ⊆ K)
    (hl : LocallyLipschitz W) : LocallyLipschitz (extend W) := by
  intro x
  by_cases hx : x ∈ upper
  · obtain ⟨a,S,hS,la⟩ := fromPlane_lip hx
    rw [nhdsWithin_eq_nhds.mpr (open_upper.mem_nhds hx)] at hS
    obtain ⟨b,T,hT,lb⟩ := hl (fromPlane x)
    have hc := fromPlane_smooth.continuousOn.continuousAt (open_upper.mem_nhds hx)
    refine ⟨b*a,upper ∩ (S ∩ fromPlane ⁻¹' T),
      inter_mem (open_upper.mem_nhds hx) (inter_mem hS (hc.preimage_mem_nhds hT)),?_⟩
    intro p hp q hq
    rw [extend,indicator_of_mem hp.1,indicator_of_mem hq.1]
    apply (lb hp.2.2 hq.2.2).trans
    rw [ENNReal.coe_mul,mul_assoc]
    exact mul_le_mul_right (la hp.2.1 hq.2.1) _
  · have hc := (hk.image toPlane_smooth.continuous).isClosed
    have out : x ∈ (toPlane '' K)ᶜ := by
      rintro ⟨p,_,rfl⟩
      exact hx (toPlane_mem p)
    have hz (p : P) (hp : p ∈ (toPlane '' K)ᶜ) : extend W p = 0 :=
      by_contra fun hn => hp (support hs hn)
    refine ⟨0,_,hc.isOpen_compl.mem_nhds out,?_⟩
    intro p hp q hq
    simp [hz p hp,hz q hq]

end
end DiamondDimerizationEntropy.LogExtension
