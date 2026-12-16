module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalScales.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalSmooth

/-! A slow period of A¹¹, boundary ramp of width A⁹ and smoothing on A⁴ blocks. The bottom layer to be replaced has depth H. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {A N H T : ℕ} [NeZero A] [NeZero N] {σ : ℕ → Bool}
  {U : Flow (Space (A^11) N)} {V : Flow (ZMod N)}
  {w : ZMod (A^11*N) → ℝ} {r c g K B : ℝ}

structure Scales (A H : ℕ) (r K : ℝ) : Prop where
  pos : 0 < r
  tiny : r ≤ 1/4
  k : 2 ≤ K
  large : 2*K ≤ A
  margin : 16 ≤ K*r^2
  fast : 1024*H*K ≤ A*r^2

structure Trial (σ : ℕ → Bool) (t : ℕ) (B r : ℝ) (V : Flow (ZMod N)) : Prop where
  free : Free 1 0 1 σ t V
  top : ∀ x, V.b t x = B
  slack : Slack V σ t r

def loss (A : ℕ) (r c g : ℝ) := ((5+4*r)/(A:ℝ))*(|c|+|g|)
def shrink (A : ℕ) (r : ℝ) := 4*r/(A:ℝ)^12

def process (A : ℕ) {N : ℕ} (r : ℝ) (U : Flow (Space (A^11) N)) :=
  shrunk (A^4*N) (Y (A^11) N) (shrink A r) U

def select (A H : ℕ) {N : ℕ} [NeZero N] (K B : ℝ)
    (w : ZMod (A^11*N) → ℝ) (S : Flow (Space (A^11) N)) :=
  mask (A^4*N) K B w ((collapse S).b (H*N))

theorem mpos (A N : ℕ) [NeZero A] [NeZero N] : 0 < A^4*N :=
  Nat.mul_pos (pow_pos (NeZero.pos A) _) (NeZero.pos N)

namespace Scales
variable (a : Scales A H r K) (u : Sealed (X (A^11) N) (Y (A^11) N) 1 σ T U)
include a

omit [NeZero A] in
theorem nn : 0 ≤ shrink A r :=
  div_nonneg (mul_nonneg (by norm_num) a.pos.le) (by positivity)

theorem le : shrink A r ≤ 1 := by
  rw [shrink,div_le_iff₀ (pow_pos (res_pos A) _),one_mul]
  exact (show 4*r ≤ 1 by linarith only [a.tiny]).trans
    (one_le_pow₀ (by exact_mod_cast NeZero.pos A))

include u
theorem valid : Sealed (X (A^11) N) (Y (A^11) N) 1 σ T (process A r U) :=
  shrunk_sealed u (mpos A N) a.nn a.le

theorem value (c g : ℝ) :
    net N U σ T (data (A^11) N (A^9) c g) ≤
      net N (process A r U) σ T (data (A^11) N (A^9) c g) + loss A r c g := by
  have l := pow_pos (NeZero.pos A) 9
  have p := smooth_value u l (pow_pos (NeZero.pos A) 4) c g
  have q := (u.evenFlow (mpos A N) (Y (A^11) N)).toFree.net_scale a.nn a.le N
    (f := data (A^11) N (A^9) c g) (C := ↑(A^11)*(|c|+|g|)) (fun p => signal_bound l c g p.2)
  refine p.trans ((add_le_add_left q _).trans_eq ?_)
  rw [add_assoc]
  congr 1
  unfold loss shrink
  push_cast
  have := res_pos A
  field_simp
  ring

theorem step (h : H*N ≤ T) (y) :
    |(collapse (process A r U)).b (H*N) (y+1) -
      (collapse (process A r U)).b (H*N) y| ≤ 2/↑(A^4*N) :=
  trace_step u (mpos A N) a.nn a.le h y

theorem drift (h : H*N ≤ T) {k : ℕ} (hk : k ≤ H*N) (y) :
    |(collapse (process A r U)).b k y -
      (collapse (process A r U)).b 0 y| ≤ 2*(H:ℝ)/(A:ℝ)^4 := by
  refine (trace_change u (mpos A N) a.nn a.le (hk.trans h) y).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  have := res_pos N
  field_simp

theorem patch (h : H*N ≤ T) (v : Trial σ (H*N) B r V) (b : Binary w) :
    Patch σ T (H*N) B (r/(A:ℝ)^12) r r (collapse (process A r U)) V
      (select A H K B w (process A r U)) := by
  refine ⟨collapse_sealed (a.valid u),v.free,v.top,h,?_,v.slack,
    div_nonneg a.pos.le (by positivity),a.pos.le,a.pos,by linarith only [a.tiny],
    mask_fits b (NeZero.pos A) a.k a.large a.margin a.fast (a.step u h) B⟩
  have m := collapse_slack u (mpos A N) a.le a.nn
  rw [show shrink A r / 4 = r/(A:ℝ)^12 by unfold shrink; ring] at m
  exact m

end Scales

end
end DiamondDimerizationEntropy.Localize
