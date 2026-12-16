module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalRoom.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalRead

/-! Finite scale conditions for accurate localization, with errors relative to the area of the region. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {A N H T : ℕ} [NeZero A] [NeZero N] {σ : ℕ → Bool}
  {U : Flow (Space (A^11) N)} {V : Flow (ZMod N)}
  {w : ZMod (A^11*N) → ℝ} {r c g K B : ℝ} {δ : ℝ}

structure Room (A H N : ℕ) [NeZero A] [NeZero N] (r K c g δ : ℝ)
    (w : ZMod (A^11*N) → ℝ) : Prop where
  scales : Scales A H r K
  region : Region w
  pos : 0 < δ
  tiny : δ ≤ 1
  height : 2*H/(A:ℝ)^4 ≤ δ
  correction : 8*H*K/(A:ℝ)^4 ≤ δ
  block : N*(4/(↑(A^4*N):ℝ)) ≤ area w*δ
  contract : shrink A r ≤ δ
  rim : 2*↑(A^4*N) * gap (slide 1 w) w ≤ area w * δ
  work : loss A r c g ≤ area w*δ
  affine : Neighborhood (A^4*N) w (signal (A^11) N (A^9) c g) (g/N)

def factor (K : ℝ) := 4*(1+5*K)

namespace Room
variable (a : Room A H N r K c g δ w)
  (u : Sealed (X (A^11) N) (Y (A^11) N) 1 σ T U)
  (h : H*N ≤ T) (hb : |B| ≤ 1)
  (good : deviation w (coarse (U.b 0)) B ≤ area w*δ)
include a

theorem mono {δ' : ℝ} (p : δ ≤ δ') (q : δ' ≤ 1) : Room A H N r K c g δ' w := by
  have z := mul_le_mul_of_nonneg_left p a.region.pos.le
  exact ⟨a.scales,a.region,a.pos.trans_le p,q,a.height.trans p,a.correction.trans p,
    a.block.trans z,a.contract.trans p,a.rim.trans z,a.work.trans z,a.affine⟩

theorem rim_weak : ↑(A^4*N)*gap (slide 1 w) w ≤ area w*δ := by
  linarith only [a.rim,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (A^4*N)) (gap_nonneg (slide 1 w) w)]

theorem fee_le (B : ℝ) (S : Flow (Space (A^11) N)) :
    ↑(H*N)*overhead (select A H K B w S) r/N ≤ area w * (4*H*r*bulkP 0) := by
  have e := a.region.perimeter (A^4*N) (a.rim_weak.trans
    (mul_le_of_le_one_right a.region.pos.le a.tiny)) a.scales.pos.le K B
    ((collapse S).b (H*N))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (H*N)))
    (res_pos N).le).trans_eq ?_
  rw [Nat.cast_mul]
  have := res_pos N
  field_simp

include u
theorem average (x) :
    |across w ((process A r U).b 0) x - across w (U.b 0) x| ≤ 2*δ := by
  apply (mul_le_mul_iff_right₀ a.region.pos).mp
  have e := across_read a.region u.base (mpos A N) a.scales.nn x
  exact e.trans ((add_le_add (mul_le_mul_of_nonneg_left a.contract a.region.pos.le) a.rim_weak).trans_eq
    (by ring))

include hb good
theorem start : deviation w ((collapse (process A r U)).b 0) B ≤ area w * (4*δ) := by
  have e := read a.region.bit u.base (mpos A N) a.scales.nn hb
  refine e.trans ?_
  linarith only [good,a.block,a.rim,mul_le_mul_of_nonneg_left a.contract a.region.pos.le]

include h
theorem along {k : ℕ} (hk : k ≤ H*N) :
    deviation w ((collapse (process A r U)).b k) B ≤ area w * (5*δ) := by
  have d := deviation_shift a.region.bit B
    (fun y => (a.scales.drift u h hk y).trans a.height)
  exact d.trans ((add_le_add_left (a.start u hb good) _).trans_eq (by ring))

theorem cutoff : gap (select A H K B w (process A r U)) w ≤ area w*(factor K*δ) := by
  have kn : 0 ≤ K := le_trans (by norm_num) a.scales.k
  refine (mask_loss a.region.bit (mpos A N) kn ((collapse (process A r U)).b (H*N)) B).trans ?_
  have b := a.along u h hb good le_rfl
  unfold factor
  linarith only [a.rim_weak,mul_le_mul_of_nonneg_left b kn]

end Room

end
end DiamondDimerizationEntropy.Localize
