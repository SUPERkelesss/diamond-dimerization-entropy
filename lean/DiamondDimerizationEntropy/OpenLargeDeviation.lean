module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenLargeDeviation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenBoundary

/-! Finite-volume surface bounds on the actual partial routing.
The error per cell can be chosen before the test, the packing and
the unweighted environment. No differentiability of pressure is used. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Grid3 ColorVertex ClosedIce Finset SurfaceBlocks Real Filter Topology
open PairGraph (domain entropy vol blockMean bulkP uniform_recovery)
open GridIce (diamond)
noncomputable section

theorem sizes {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in atTop, 0 < d ∧ GoodSize d ε ∧ rimFrac d ≤ ε :=
  (eventually_gt_atTop 0).and ((good_sizes he).and (rim_limit.eventually (ge_mem_nhds he)))

namespace Packing
variable {N I : Type} {r : Routing N} {w : Finset (Slot N)} {d : ℕ}
  (P : Packing d I r w)

def current (F : Fields d I) (k : Port N) := P.coord k (F - half d I)

def Joined (F : Fields d I) :=
  ∀ p ∈ w, P.Inside p.1 → P.Inside (r p).1 →
    P.current F (src p) = P.current F (dst (r p))

def Sealed (F : Fields d I) :=
  ∀ p ∈ w, P.current F (src p) = P.current F (dst (r p))

theorem coord_inner {p : Slot N} (h : P.Inner p) (F : Fields d I) :
    P.current F (src p) = P.current F (dst (r p)) := by
  obtain ⟨i,x,y,k,e,rfl⟩ := h
  rw [(P.bond i x y k e).2]
  unfold current src dst
  rw [P.coord_in,P.coord_in]
  have eq : wire x false k = wire y true k := by
    apply Subtype.ext
    change (x.val,k) = (GridIce.src diamond k y.val,k)
    rw [← e,GridIce.src_dst]
  rw [eq]

variable [DecidableEq N] [Fintype N] [Covered P]

theorem joined {F : Fields d I} (h : P.assembly.Internal F) : P.Joined F := by
  intro p hp a b
  by_cases k : p ∈ P.kept
  · exact P.coord_inner (((P.mem_kept p).mp k).2.resolve_right (fun t => t.1 a)) F
  have e := h p (mem_sdiff.mpr ⟨hp,k⟩) (fun x =>
    sub_eq_zero.mpr ((P.extra_in _ b x).trans (P.extra_in _ a x).symm))
  exact (sub_eq_zero.mp e).symm

theorem closed {F : Fields d I} (h : P.Sealed F) : P.assembly.Closed F :=
  fun p hp => sub_eq_zero.mpr (h p (mem_sdiff.mp hp).1).symm

variable [Fintype I] [DecidableEq I] {ε : ℝ} {t : Finset (Port N)}

theorem upper (hd : 0 < d) (good : GoodSize d ε)
    (inside : ∀ k ∈ t, P.Inside k.1.1) (free : Exposed r w t) (g : Port N → ℝ) :
    ∃ F, Feasible F ∧ P.Joined F ∧
      action r w t g ≤ (∑ k ∈ t, g k * P.current F k) -
        (∑ i, vol d * (bulkP 0 - entropy (blockMean (F i)))) +
          Fintype.card I * vol d * (rimFrac d + ε) := by
  obtain ⟨F,hf,hj,q⟩ := P.assembly.upper_value good (P.certified inside free g) P.certified_zero
  have eq : (∑ k ∈ t, g k * P.current F k) = P.score t g F - P.score t g (half d I) := by
    rw [← map_sub,score_apply]
    rfl
  refine ⟨F,hf,P.joined hj,?_⟩
  rw [P.action_eq inside,eq]
  unfold Assembly.penalty at q
  linarith only [q,P.error_le hd ε]

theorem lower (hd : 0 < d) (good : GoodSize d ε)
    (inside : ∀ k ∈ t, P.Inside k.1.1) (free : Exposed r w t) (g : Port N → ℝ)
    {F : Fields d I} (sealed : P.Sealed F) {H : I → ℝ} (rate : Rate F H) :
    (∑ k ∈ t, g k * P.current F k) - (∑ i, (vol d * bulkP 0 - H i)) -
      Fintype.card I * vol d * (rimFrac d + ε) ≤ action r w t g := by
  have q := P.assembly.lower_value good (P.certified inside free g) P.certified_zero
    rate (P.closed sealed)
  have eq : (∑ k ∈ t, g k * P.current F k) = P.score t g F - P.score t g (half d I) := by
    rw [← map_sub,score_apply]
    rfl
  rw [P.action_eq inside,eq]
  linarith only [q,P.error_le hd ε]

theorem smooth_lower (hd : 0 < d) (good : GoodSize d ε)
    (inside : ∀ k ∈ t, P.Inside k.1.1) (free : Exposed r w t) (g : Port N → ℝ)
    {F : Fields d I} (hf : Feasible F) (sealed : P.Sealed F)
    {a : I → PairGraph.Tilt} (ha : ∀ i, a i ∈ domain)
    {q δ : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (gap : ∀ i j, δ ≤ a i j ∧ a i j ≤ 1-δ)
    (near : ∀ i e, |F i e - a i e.val.2| ≤ q*δ) :
    (∑ k ∈ t, g k * P.current F k) -
      (∑ i, vol d * (bulkP 0 - (1-q) * entropy (a i))) -
      Fintype.card I * vol d * (rimFrac d + ε) ≤ action r w t g := by
  have rate : Rate F (fun i => (1-q) * (vol d * entropy (a i))) :=
    fun i => uniform_recovery (ha i) hq hq' (gap i) (hf i) (near i)
  have h := P.lower hd good inside free g sealed rate
  simpa only [mul_sub,mul_left_comm (vol d) (1-q)] using h

end Packing
end
end DiamondDimerizationEntropy.OpenRouting
