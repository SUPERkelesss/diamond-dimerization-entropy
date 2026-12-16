module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalCoarse.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalDual
public import DiamondDimerizationEntropy.LocalWeights

/-! The zero block means of the difference between a trace and its profile control its pairing against every smoothed test. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {L N m : ℕ} [NeZero L] [NeZero N] {b : Space L N → ℝ}
  {f : ZMod (L*N) → ℝ}

def coarse (b : Space L N → ℝ) (y : ZMod (L*N)) := profile b (band N y)

omit [NeZero L] in
theorem mean_bound (h : ∀ p, |b p| ≤ 1) (y) : |meanX b y| ≤ 1 :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => h _)

theorem coarse_bound (h : ∀ p, |b p| ≤ 1) (y) : |coarse b y| ≤ 1 :=
  profile_bound _ h _

theorem block_dot (b : Space L N → ℝ) (f : ZMod L → ℝ) :
    dot (fun y => f (band N y)) (meanX b - coarse b) = 0 := by
  rw [dot,pack_avg]
  simp only [Pi.sub_apply,coarse,band_pack,← mul_expect,expect_sub_distrib,Fintype.expect_const]
  simp [meanX,profile]

theorem walk_bound {M : ℕ} {f : ZMod M → ℝ} {D : ℝ}
    (hi : ∀ y, |f (y+1)-f y| ≤ D) (y) (n : ℕ) :
    |f (y+n)-f y| ≤ n*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_mul,one_mul,add_comm (_*D)]
    exact (abs_sub_le _ (f (y+n)) _).trans (add_le_add (hi _) ih)

theorem block_error (hb : ∀ p, |b p| ≤ 1) (hm : 0 < m) (hf : ∀ y, |f y| ≤ 1) :
    |dot (symmetric m 1 f) (meanX b - coarse b)| ≤ N*(4/(m:ℝ)) := by
  let u := symmetric m 1 f
  let v := fun i : ZMod L => u (↑i.val * N)
  have step (y) : |u y - v (band N y)| ≤ N*(2/(m:ℝ)) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (pack L N).surjective y
    rw [band_pack,pack_eq]
    have h : ∀ y, |u (y+1)-u y| ≤ 2/(m:ℝ) := by simpa only [mul_one] using sym_step hm 1 hf
    exact (walk_bound h _ j.val).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.val_lt.le) (by positivity))
  rw [← sub_zero (dot _ _),← block_dot b v,dot,dot,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun y _ => ?_)
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul (step y) ((abs_sub _ _).trans (add_le_add (mean_bound hb _) (coarse_bound hb _)))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end
end DiamondDimerizationEntropy.Localize
