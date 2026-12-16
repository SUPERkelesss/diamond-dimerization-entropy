module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsRay.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsDomain
public import DiamondDimerizationEntropy.GibbsExposure
import Mathlib.Topology.Sequences

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

theorem contact_nearby {v : Tilt} {ε : ℝ}
    (bound : ∀ b ∈ contacts h, work v b - work v a < ε) :
    ∀ᶠ k in 𝓝 h, ∀ b ∈ contacts k, work v b - work v a < ε := by
  by_contra! q
  obtain ⟨k,kl,bad⟩ := frequently_iff_seq_forall.mp q
  choose x hx bx using bad
  obtain ⟨w,hw,φ,p,lim⟩ := compact_domain.tendsto_subseq
    (x := x) (fun i => (hx i).1)
  have cw := contact_closed (kl.comp p.tendsto_atTop) lim (fun i => hx (φ i)) hw
  have u : ε ≤ work v w - work v a := ge_of_tendsto
    ((work_limit (f := fun _ => v) tendsto_const_nhds lim).sub_const (work v a))
    (.of_forall (fun i => bx (φ i)))
  exact u.not_gt (bound w cw)

theorem ray_support {v : Tilt} {ε : ℝ}
    (bound : ∀ b ∈ contacts h, work v b - work v a < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), bulkP (ray h v t) - t*work v a < bulkP h + t*ε := by
  have conv : Tendsto (fun t => ray h v t) (𝓝[>] (0:ℝ)) (𝓝 h) :=
    ray_move h v (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [conv.eventually (contact_nearby bound),self_mem_nhdsWithin] with t q ht
  obtain ⟨x,hx⟩ := contact_exists (ray h v t)
  have g := hx.2 h
  rw [work_sub,ray_work] at g
  linarith only [g,mul_lt_mul_of_pos_left (q x hx) (show 0 < t from ht)]

theorem log_two_small : Tendsto (fun d => Real.log 2 / vol d) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  unfold vol
  rw [card_cube,Nat.cast_le]
  have t : 1 ≤ 2*n+1 := by omega
  exact le_trans (by omega : n ≤ 2*n+1) (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem Exposed.probes {v : Tilt} (e : Exposed h a v) {ε : ℝ} (he : 0 < ε)
    (i : Fin 4) : ∃ (l : Tilt) (t : ℝ), 0 < t ∧ ∀ᶠ d in atTop,
        blockCost d h (probe d a l t i) ≤ bulkP h + t*ε := by
  obtain ⟨l,g⟩ := e.test (half_pos he)
  have p := ray_support (h := h) (a := a) (v := plus l i) (fun b hb => (g i b hb).1)
  have q := ray_support (h := h) (a := a) (v := minus l i) (fun b hb => (g i b hb).2)
  obtain ⟨t,tp,tq,ht⟩ := (p.and (q.and (eventually_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0))).exists
  have ht' : 0 < t := ht
  refine ⟨l,t,ht',?_⟩
  filter_upwards [((pressure_limit _).sub_const _).eventually (ge_mem_nhds tp),
    ((pressure_limit _).sub_const _).eventually (ge_mem_nhds tq),
    log_two_small.eventually (ge_mem_nhds (show 0 < t*(ε/2) by positivity))] with d dp dq d2
  apply (probe_bound d a h l t i dp dq).trans
  change Real.log 2 / vol d ≤ _ at d2
  linarith only [d2]
end

end DiamondDimerizationEntropy.PairGraph
