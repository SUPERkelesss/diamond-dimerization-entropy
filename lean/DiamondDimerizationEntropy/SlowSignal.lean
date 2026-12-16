module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowSignal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowRamp

/-! The slow boundary test at fast-scale amplitude L. A positive
step is used so that its slow-height limit has normal current equal
to minus the derivative in the step problem. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N l j : ℕ} [NeZero L] [NeZero N] {c g : ℝ}

def edge (L N : ℕ) := (L/2)*N
def signal (L N l : ℕ) (c g : ℝ) : ZMod (L*N) → ℝ := washed (M := L*N) (edge L N) (l*N) (L*c) (g/N)
def data (L N l : ℕ) (c g : ℝ) := vertical N (signal L N l c g)

def size (L : ℕ) (c g : ℝ) := 3*L*(|c| + |g|)

theorem size_nonneg (L : ℕ) (c g : ℝ) : 0 ≤ size L c g := by unfold size; positivity

theorem amp (L N : ℕ) [NeZero N] (c g : ℝ) :
    |L*c| + |g/(N:ℝ)| * ↑(L*N) = L*(|c| + |g|) := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),abs_div,abs_of_pos (res_pos N),
    Nat.cast_mul]
  have := res_pos N
  field_simp

theorem signal_bound (hl : 0 < l) (c g : ℝ) (y : ZMod (L*N)) :
    |signal L N l c g y| ≤ L*(|c| + |g|) :=
  (washed_bound (Nat.mul_pos hl (NeZero.pos N)) _ _ _ y).trans_eq (amp L N c g)

theorem data_budget (hl : 0 < l) (c g : ℝ) :
    Budget N (X L N) (Y L N) (2*(L*(|c| + |g|))) (data L N l c g) := by
  rw [← amp L N c g]
  exact washed_budget hl _ _ _

theorem shifted_budget (hl : 0 < l) (hj : j ≤ L) (c g : ℝ) :
    Budget N (X L N) (Y L N) (size L c g)
      (fun p => data L N l c g (p + hopY L N j)+g*j) := by
  apply (((data_budget (L := L) (N := N) hl c g).shift (hopY L N j)).add_const _).mono
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  unfold size
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (abs_nonneg g),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (abs_nonneg c)]

theorem signal_step (hl : 0 < l) {p : ZMod (L*N)}
    (h : clear (edge L N) (1+l*N) p) :
    signal L N l c g (p+1) = signal L N l c g p - g/N := by
  simpa [signal] using washed_step (Nat.mul_pos hl (NeZero.pos N)) _ (L*c) (g/N) h

theorem signal_move (hl : 0 < l) {p : ZMod (L*N)}
    (h : clear (edge L N) (j*N+l*N) p) :
    signal L N l c g (p+(↑(j*N):ZMod (L*N))) + g*j = signal L N l c g p := by
  rw [signal,washed_step (Nat.mul_pos hl (NeZero.pos N)) _ _ _ h,Nat.cast_mul j N]
  have := res_pos N
  field_simp
  ring

theorem data_extent (hl : 0 < l) (c g : ℝ) (j : ℕ) :
    extent (data L N l c g) (fun p => data L N l c g (p+hopY L N j)+g*j) ≤
      2*((j:ℝ)+l)/L := by
  let t := j*N+l*N
  let a := data L N l c g
  have b (p : Space L N) : changed a (fun z => a (z+hopY L N j)+g*j) p ≤
      hit (L*N) t p.2 + hit (edge L N) t p.2 := by
    rw [changed]
    split
    · exact add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _)
    next ne =>
      apply unclean
      intro clean
      exact ne (signal_move (c := c) (g := g) (j := j) hl clean).symm
  refine (expect_le_expect fun p _ => b p).trans ?_
  rw [avg_rect]
  simp only [Fintype.expect_const,expect_add_distrib]
  refine (add_le_add (hit_mean (L*N) t) (hit_mean (edge L N) t)).trans_eq ?_
  unfold t
  push_cast
  have := res_pos L
  have := res_pos N
  field_simp
  ring

end
end DiamondDimerizationEntropy.Slow
