module

public import DiamondDimerizationEntropy.SlowVary
public import DiamondDimerizationEntropy.SwitchCost

/-! Moving a block average vertically. Averaging over a run of m
blocks is exactly averaging over mN microscopic sites. Only the two
ends of the run can contribute to a change in the vertical current. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open Prism (width)
open scoped BigOperators
noncomputable section

variable {L N T d m l k t : ℕ} [NeZero L] [NeZero N]
  {U : Flow (Space L N)} {σ : ℕ → Bool}
  {κ η δ ζ a g D : ℝ}

theorem profile_run (b : Space L N → ℝ) (m : ℕ) (i : ZMod L) :
    running m 1 (profile b) i = running (m*N) 1 (meanX b) (pack L N (i,0)) := by
  let f (j : ℕ) := meanX b (pack L N (i,0) + (j:ZMod (L*N)))
  have h (j : ℕ) : profile b (i+j) = (∑ r ∈ range N, f (j*N+r))/N := by
    have e : profile b (i+j) = 𝔼 r : ZMod N, f (j*N+r.val) := by
      refine expect_congr rfl fun r _ => ?_
      unfold f
      rw [Nat.cast_add,← add_assoc,pack_move]
      change meanX b _ = _
      rw [pack_eq,pack_eq,ZMod.val_zero,Nat.cast_zero,add_zero]
    rw [e,zavg_val N (fun r => f (j*N+r)),expect_eq_sum_div_card,card_range]
  have e (n : ℕ) : (∑ j ∈ range n, profile b (i+j)) =
      (∑ r ∈ range (n*N), f r)/N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,h,Nat.succ_mul,sum_range_add,add_div]
  simp only [running,nsmul_eq_mul,mul_one,expect_eq_sum_div_card,card_range]
  rw [e,Nat.cast_mul,div_div, mul_comm (m:ℝ) (N:ℝ)]

theorem profile_motion (u : Sealed (X L N) (Y L N) 1 σ T U)
    (hm : 0 < m) (ht : t ≤ T) (i : ZMod L) :
    |running m 1 (profile (U.b 0)) i - running m 1 (profile (U.b t)) i| ≤
      t*(2/↑(m*N)) := by
  let V := collapse U
  let y := pack L N (i,0)
  have v : Sealed 0 1 1 σ T V := collapse_sealed u
  have l := Nat.mul_pos hm (NeZero.pos N)
  have step (k) (hk : k < T) :
      |running (m*N) 1 (V.b k) y - running (m*N) 1 (V.b (k+1)) y| ≤
        2/↑(m*N) := by
    have p := running_step l 1 (fun z => (v.ok.bounds hk z).2.2) (y-1)
    rw [sub_add_cancel,mul_one] at p
    have eq (z) : V.b k z - V.b (k+1) z = V.q k z - V.q k (z-1) := by
      rw [v.div k hk z]
      simp [diff]
    unfold running at p ⊢
    rw [← expect_sub_distrib] at p ⊢
    simp only [eq,sub_add_eq_add_sub] at p ⊢
    exact p
  rw [profile_run,profile_run]
  change |running (m*N) 1 (V.b 0) y - running (m*N) 1 (V.b t) y| ≤ _
  induction t with
  | zero => simp
  | succ k ih =>
    exact (abs_sub_le _ (running (m*N) 1 (V.b k) y) _).trans
      ((add_le_add (ih (by omega)) (step k ht)).trans_eq (by push_cast; ring))

theorem mean_profile (b : Space L N → ℝ) :
    (𝔼 i, |profile b i|) ≤ 𝔼 p, |b p| := by
  rw [avg_blocks]
  exact expect_le_expect fun _ _ => (abs_expect_le _ _).trans
    (expect_le_expect fun _ _ => abs_expect_le _ _)

theorem mean_run (b : ZMod L → ℝ) (hm : 0 < m) :
    (𝔼 i, |running m 1 b i|) ≤ 𝔼 i, |b i| := by
  refine (expect_le_expect fun _ _ => abs_expect_le _ _).trans ?_
  rw [expect_comm]
  exact expect_le (nonempty_range_iff.mpr hm.ne') fun j _ =>
    (slide_mean (j • (1:ZMod L)) (fun i => |b i|)).le

theorem trace_read (u : Sealed (X L N) (Y L N) 1 σ T U)
    (r : Vary (profile (U.b 0)) κ) (hm : 0 < m) (ml : m ≤ L)
    (hs : 0 < δ) (h : κ ≤ δ) (e : (m:ℝ)/L ≤ δ^2) (ht : t ≤ T) :
    (𝔼 i, |profile (U.b 0) i|) ≤
      (𝔼 p, |U.b t p|) + t*(2/↑(m*N)) + 68*δ := by
  let b := profile (U.b 0)
  let v := profile (U.b t)
  have l := (mean_run v hm).trans (mean_profile (U.b t))
  refine le_trans ?_ (add_le_add (add_le_add l le_rfl) (r.variation hm ml hs h e))
  rw [← Fintype.expect_const (ι := ZMod L) ((t:ℝ)*(2/↑(m*N))),
    ← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have s : |running m 1 b i - b i| ≤ oscillation m b i := by
    simpa only [running,nsmul_eq_mul,mul_one,expect_sub_distrib,oscillation,
      expect_const (nonempty_range_iff.mpr hm.ne')] using
        abs_expect_le (range m) (fun j => b (i+j)-b i)
  have p : |running m 1 b i - running m 1 v i| ≤ t*(2/↑(m*N)) := profile_motion u hm ht i
  change |b i| ≤ |running m 1 v i| + _ + oscillation m b i
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp s,abs_le.mp p,
    le_abs_self (running m 1 v i),neg_le_abs (running m 1 v i)]

end
end DiamondDimerizationEntropy.Slow
