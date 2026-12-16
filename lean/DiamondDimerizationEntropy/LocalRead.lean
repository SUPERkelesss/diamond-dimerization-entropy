module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalRead.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalDeviation

/-! The same preprocessing controls the slow mean and preserves the fast trace integrated over the region. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {m M N L : ℕ} [NeZero M] [NeZero L] [NeZero N] {s B : ℝ}

theorem sym_squeeze {b : G → ℝ} (h : ∀ p, |b p| ≤ 1) (hm : 0 < m)
    (hs : 0 ≤ s) (z p : G) :
    |(1-s)*symmetric m z b p - symmetric m z b p| ≤ s := by
  rw [sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg hs]
  exact mul_le_of_le_one_right hs ((sym_bound hm z h p).trans (by norm_num))

omit [NeZero N] in
theorem across_read {U : Flow (Rect N M)} {w : ZMod M → ℝ} (a : Region w)
    (h : ∀ p, |U.b 0 p| ≤ 1) (hm : 0 < m) (hs : 0 ≤ s) (x) :
    area w * |across w ((shrunk m (north N M) s U).b 0) x - across w (U.b 0) x| ≤
      area w * s + m*gap (slide 1 w) w := by
  let b := fun y => U.b 0 (x,y)
  have e : |across w ((shrunk m (north N M) s U).b 0) x -
      (𝔼 y ∈ sites w, symmetric m 1 b y)| ≤ s := by
    refine abs_mean a.ne fun y _ => ?_
    rw [show symmetric m 1 b y = symmetric m (north N M) (U.b 0) (x,y)
      from (sym_vertical m _ x y).symm]
    exact sym_squeeze h hm hs _ _
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (𝔼 y ∈ sites w, symmetric m 1 b y) _)
    a.pos.le).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left e a.pos.le) ?_
  rw [← abs_of_pos a.pos,← abs_mul, mul_sub,a.weigh,a.across]
  exact sym_test hm _ w (b := b) (fun y => (h (x,y)).trans (by norm_num))

theorem read {U : Flow (Space L N)} {w : ZMod (L*N) → ℝ} (a : Binary w)
    (h : ∀ p, |U.b 0 p| ≤ 1) (hm : 0 < m) (hs : 0 ≤ s) (hb : |B| ≤ 1) :
    deviation w ((collapse (shrunk m (Y L N) s U)).b 0) B ≤ deviation w (coarse (U.b 0)) B +
      N*(4/(m:ℝ)) + 2*m*gap (slide 1 w) w + area w*s := by
  refine (deviation_shift a B (b' := symmetric m 1 (meanX (U.b 0))) ?_).trans
    (add_le_add_left (coarse_deviation a hm h hb) _)
  intro y
  rw [shrunk,collapse_scale,Flow.scale]
  change |(1-s)*meanX (symmetric m (north N (L*N)) (U.b 0)) y - _| ≤ _
  rw [sym_mean]
  exact sym_squeeze (mean_bound h) hm hs _ _

end
end DiamondDimerizationEntropy.Localize
