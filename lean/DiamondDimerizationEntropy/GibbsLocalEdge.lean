module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsLocalEdge.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsWindowLimit
public import DiamondDimerizationEntropy.GibbsDomain

/-! Spatial averaging at a fixed bond of a free block. This includes
a stub whose source lies outside the block. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology
noncomputable section

private theorem sum_missing {A B : Finset Cell} (hs : A ⊆ B) (X : Bits) (i : Fin 4) :
    0 ≤ totalAt B i X - totalAt A i X ∧
    totalAt B i X - totalAt A i X ≤ (B.card : ℝ) - A.card := by
  unfold totalAt
  rw [← sum_sdiff_eq_sub hs,← Nat.cast_sub (card_le_card hs),← card_sdiff_of_subset hs]
  refine ⟨sum_nonneg (fun _ _ => Nat.cast_nonneg _),?_⟩
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_).trans_eq (by simp)
  unfold flow
  cases X (x,i) <;> simp

private theorem sample_edge {N d : ℕ} (hn : d ≤ N) (X : Bits)
    {e : Wire} (he : e ∈ edges diamond (cube 0 d)) :
    |(∑ o ∈ cube 0 (N-d), flow (piece d o X) e) - totalAt (cube 0 N) e.2 X| ≤
    vol (N+1) - vol (N-d) := by
  let A := (cube 0 (N-d)).image (fun o => o+e.1)
  have inj : Function.Injective (fun o : Cell => o+e.1) := fun _ _ h => add_right_cancel h
  have sub : A ⊆ cube 0 (N+1) := by
    intro p hp
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hp
    have hy : e.1 ∈ cube 0 (d+1) := by
      rcases (mem_edges diamond _ e).mp he with h|h
      · exact cube_mono 0 (Nat.le_succ _) h
      exact cube_step h (symm_mem_cube (dst_mem diamond _ _))
    have z : o+e.1 ∈ cube o (d+1) := by
      simpa only [mem_cube,Prod.fst_add,Prod.snd_add,add_sub_cancel_left,
        Prod.fst_zero,Prod.snd_zero,sub_zero] using hy
    simpa only [← Nat.add_assoc, Nat.sub_add_cancel hn] using cube_ball ho z
  have eq : ∑ o ∈ cube 0 (N-d), flow (piece d o X) e = totalAt A e.2 X := by
    unfold totalAt A
    rw [sum_image inj.injOn]
    exact sum_congr rfl fun o _ => by simp only [piece,flow,clip,he,ite_true,shift]
  have a := sum_missing sub X e.2
  have b := sum_missing (cube_mono 0 (Nat.le_succ N)) X e.2
  have le : (A.card : ℝ) ≤ (cube 0 N).card := by
    unfold A
    rw [card_image_of_injOn inj.injOn]
    exact_mod_cast card_le_card (cube_mono 0 (Nat.sub_le N d))
  rw [eq,abs_le,vol,vol,← show A.card = (cube 0 (N-d)).card from
    card_image_of_injOn inj.injOn]
  constructor <;> linarith

def observed (N d : ℕ) (h : Tilt) (e : Wire) :=
  (∑ o ∈ cube 0 (N-d), expectation diamond (cube 0 N) h
    (fun X => flow (piece d o X) e)) / vol N

theorem observed_diff {N d : ℕ} (hn : d ≤ N) (h : Tilt)
    {e : Wire} (he : e ∈ edges diamond (cube 0 d)) :
    |observed N d h e - slope N h e.2| ≤ (vol (N+1) - vol (N-d))/vol N := by
  have den (X : Table diamond (cube 0 N)) : 0 ≤ density diamond (cube 0 N) h X :=
    div_nonneg (Real.exp_pos _).le (part_pos _ _ _).le
  rw [observed,show slope N h e.2 =
    expectation diamond (cube 0 N) h (totalAt (cube 0 N) e.2) / vol N from rfl,
    ← sub_div,abs_div,abs_of_pos (vol_pos N),div_le_div_iff_of_pos_right (vol_pos N)]
  unfold expectation
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun X => density diamond (cube 0 N) h X * (vol (N+1) - vol (N-d)))
      fun X _ => ?_).trans_eq ?_)
  · rw [← mul_sum,← mul_sub,abs_mul,abs_of_nonneg (den X)]
    exact mul_le_mul_of_nonneg_left (sample_edge hn X.val he) (den X)
  · rw [← sum_mul,sum_density,one_mul]

theorem observed_limit {N : ℕ → ℕ} {h a : Tilt}
    (grow : Tendsto N atTop atTop) (ha : Tendsto (fun i => slope (N i) h) atTop (𝓝 a))
    {d : ℕ} {e : Wire} (he : e ∈ edges diamond (cube 0 d)) :
    Tendsto (fun i => observed (N i) d h e) atTop (𝓝 (a e.2)) := by
  have t : Tendsto (fun n : ℕ => (vol (n+1) - vol (n-d))/vol n) atTop (𝓝 0) := by
    have z := excess_limit.add ((tendsto_const_nhds (x := (1:ℝ))).sub (small_collar d))
    rw [sub_self,add_zero] at z
    refine z.congr' (.of_forall fun n => ?_)
    change (vol (n+1) - vol n)/vol n + (1 - vol (n-d)/vol n) = _
    rw [← div_self (vol_pos n).ne', ← sub_div, ← add_div]
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [grow.eventually (eventually_ge_atTop d),
    (t.comp grow).eventually (gt_mem_nhds (half_pos hp)),
    Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ha e.2) (ε/2) (half_pos hp)] with n hn hc hs
  rw [Real.dist_eq] at hs ⊢
  exact (abs_sub_le _ (slope (N n) h e.2) _).trans_lt
    ((add_lt_add ((observed_diff hn h he).trans_lt hc) hs).trans_eq (add_halves ε))

end
end DiamondDimerizationEntropy.PairGraph
