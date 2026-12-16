module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalSmooth.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshShrink
public import DiamondDimerizationEntropy.LocalJensen
public import DiamondDimerizationEntropy.LocalMaskLoss

/-! After smoothing in the slow direction the averaged normal trace varies little with depth. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T m : ℕ} [NeZero N] {σ : ℕ → Bool} {U : Flow (Rect N M)}
  {s : ℝ}

theorem collapse_scale (U : Flow (Rect N M)) (s : ℝ) :
    collapse (U.scale s) = (collapse U).scale s := by
  simp only [collapse,Mesh.Flow.scale,meanX,mul_expect]
  rfl

theorem collapse_slack (u : Sealed (east N M) (north N M) 1 σ T U)
    (hm : 0 < m) (h : s ≤ 1) (hs : 0 ≤ s) :
    Slack (collapse (shrunk m (north N M) s U)) σ T (s/4) := by
  rw [shrunk,collapse_scale]
  exact Slack.scale (collapse_sealed (u.evenFlow hm _)).toFree h hs

theorem trace_step (u : Sealed (east N M) (north N M) 1 σ T U)
    (hm : 0 < m) (hs : 0 ≤ s) (h : s ≤ 1) {k : ℕ} (hk : k ≤ T) (y) :
    |(collapse (shrunk m (north N M) s U)).b k (y+1) -
      (collapse (shrunk m (north N M) s U)).b k y| ≤ 2/m := by
  refine abs_mean (f := fun x => (shrunk m (north N M) s U).b k (x,y+1))
    (g := fun x => (shrunk m (north N M) s U).b k (x,y)) univ_nonempty fun x _ => ?_
  have e := shrunk_step hm (north N M) hs h (u.toFree.bound hk) (x,y)
  rw [show (x,y)+north N M = (x,y+1) by simp [north]] at e
  exact e

theorem vertical_step (u : Sealed (east N M) (north N M) 1 σ T U)
    (hm : 0 < m) (hs : 0 ≤ s) (h : s ≤ 1) {k : ℕ} (hk : k < T) (y) :
    |(collapse (shrunk m (north N M) s U)).b k y -
      (collapse (shrunk m (north N M) s U)).b (k+1) y| ≤ 2/m := by
  have b : ∀ p, |U.q k p| ≤ 1 := fun p => (u.ok.bounds hk p).2.2
  rw [(collapse_sealed (shrunk_sealed u hm hs h)).div k hk,one_mul,add_sub_cancel_left,
    diff,sub_zero,sub_self,zero_add,diff]
  refine abs_mean (f := fun x => (shrunk m (north N M) s U).q k (x,y))
    (g := fun x => (shrunk m (north N M) s U).q k (x,y-1)) univ_nonempty fun x _ => ?_
  have e := shrunk_step hm (north N M) hs h b (x,y-1)
  rw [show (x,y-1)+north N M = (x,y) by simp [north]] at e
  exact e

theorem trace_change (u : Sealed (east N M) (north N M) 1 σ T U)
    (hm : 0 < m) (hs : 0 ≤ s) (h : s ≤ 1) {k : ℕ} (hk : k ≤ T) (y) :
    |(collapse (shrunk m (north N M) s U)).b k y -
      (collapse (shrunk m (north N M) s U)).b 0 y| ≤ 2*(k:ℝ)/m := by
  rw [abs_sub_comm,← tel_nat (fun i => (collapse (shrunk m (north N M) s U)).b i y)
    (Nat.zero_le k)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2/(m:ℝ))
    fun i hi => vertical_step u hm hs h ((mem_Ico.mp hi).2.trans_le hk) y).trans_eq ?_)
  rw [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul]; ring

end
end DiamondDimerizationEntropy.Localize
