module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowMean.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowReward

/-! Projection to a slow current by averaging the fast coordinate.
The Jensen inequality is pointwise in the slow variable and depth,
so it can also be used on only part of the surface. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

open Prism
open PairGraph (domain)
variable {N M T : ℕ} [NeZero N] [NeZero M] {σ : ℕ → Bool}
  {U : Flow (Rect N M)} {V : Flow (ZMod M)}

def meanX (b : Rect N M → ℝ) (y : ZMod M) := 𝔼 x, b (x,y)

def collapse (U : Flow (Rect N M)) : Flow (ZMod M) where
  b k := meanX (U.b k)
  j k := meanX (U.j k)
  q k := meanX (U.q k)

def extendX (N : ℕ) (V : Flow (ZMod M)) : Flow (Rect N M) where
  b k := vertical N (V.b k)
  j k := vertical N (V.j k)
  q k := vertical N (V.q k)

omit [NeZero M] in
theorem mean_diff_X (b : Rect N M → ℝ) (y : ZMod M) :
    meanX (diff (east N M) b) y = 0 := by
  simpa [diff,east,meanX] using diff_mean (1:ZMod N) (fun x => b (x,y))

omit [NeZero M] in
theorem mean_diff_Y (b : Rect N M → ℝ) (y : ZMod M) :
    meanX (diff (north N M) b) y = diff 1 (meanX b) y := by
  simp [diff,north,meanX,expect_sub_distrib]

omit [NeZero M] in
theorem collapse_row (U : Flow (Rect N M)) (σ : ℕ → Bool) (k : ℕ) (y : ZMod M) :
    (collapse U).row σ k y = 𝔼 x, U.row σ k (x,y) :=
  marks_avg univ_nonempty _ _ _ _

omit [NeZero M] in
theorem collapse_sealed (a : Sealed (east N M) (north N M) 1 σ T U) :
    Sealed 0 1 1 σ T (collapse U) := by
  refine ⟨⟨?_,?_,?_⟩,fun y => by simp [collapse,meanX,a.top]⟩
  · intro k hk y
    have e : meanX (U.b k) y = meanX (U.b (k+1)) y +
        meanX (diff (east N M) (U.j k)) y + meanX (diff (north N M) (U.q k)) y := by
      simp only [meanX,a.div k hk,one_mul,expect_add_distrib,add_assoc]
    rw [mean_diff_X,mean_diff_Y,add_zero] at e
    simpa only [collapse,diff,sub_zero,sub_self,zero_add,one_mul] using e
  · intro k hk y
    rw [collapse_row]
    exact mean_mem univ_nonempty fun x _ => a.ok k hk _
  intro y
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => a.base _)

omit [NeZero N] [NeZero M] in
theorem extendX_sealed (N : ℕ) (a : Sealed 0 1 1 σ T V) :
    Sealed (east N M) (north N M) 1 σ T (extendX N V) := by
  refine ⟨⟨?_,fun k hk p => a.ok k hk p.2,fun p => a.base p.2⟩,fun p => a.top p.2⟩
  intro k hk p
  simpa [extendX,vertical,east,north,diff] using a.div k hk p.2

omit [NeZero M] in
theorem collapse_cost (a : U.Admits σ T) {k : ℕ} (hk : k < T) (y : ZMod M) :
    charge ((collapse U).row σ k y) ≤ 𝔼 x, charge (U.row σ k (x,y)) := by
  rw [collapse_row]
  exact jensen univ_nonempty fun x _ => a k hk _

theorem collapse_gain (U : Flow (Rect N M)) (f : ZMod M → ℝ) :
    gain (collapse U) f = gain U (vertical N f) := by
  rw [gain,gain,avg_rect]
  simp only [collapse,meanX,mul_expect,vertical]

theorem collapse_net (a : U.Admits σ T) (f : ZMod M → ℝ) :
    net N U σ T (vertical N f) ≤ net N (collapse U) σ T f := by
  rw [net,net,collapse_gain]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (res_pos N).le
  refine sum_le_sum fun k hk => ?_
  rw [avg_rect]
  exact expect_le_expect fun y _ => collapse_cost a (mem_range.mp hk) y

theorem extendX_net (N : ℕ) [NeZero N] (V : Flow (ZMod M)) (σ : ℕ → Bool) (T : ℕ)
    (f : ZMod M → ℝ) :
    net N (extendX N V) σ T (vertical N f) = net N V σ T f := by
  simp only [net,gain,energy,avg_rect,vertical,Flow.row,extendX,Fintype.expect_const]

end
end DiamondDimerizationEntropy.Slow
