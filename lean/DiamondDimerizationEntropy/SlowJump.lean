module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowJump.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowTrace

/-! A periodic step plus a ramp, with each jump spread by a running
average. All translations are exactly affine outside two short arcs. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {M : ℕ} [NeZero M]

def hit (w n : ℕ) (p : ZMod M) := if p.val < w ∧ w ≤ p.val+n then (1:ℝ) else 0

omit [NeZero M] in
theorem hit_nonneg (w n : ℕ) (p : ZMod M) : 0 ≤ hit w n p := by
  unfold hit
  split <;> norm_num

theorem hit_mean (w n : ℕ) : (𝔼 p : ZMod M, hit w n p) ≤ (n:ℝ)/M := by
  have e : (𝔼 p : ZMod M, hit w n p) =
      𝔼 k ∈ range M, if k < w ∧ w ≤ k+n then (1:ℝ) else 0 :=
    zavg_val M fun k => if k < w ∧ w ≤ k+n then (1:ℝ) else 0
  rw [e,expect_eq_sum_div_card,← sum_filter,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (res_pos M).le
  apply Nat.cast_le.mpr
  refine (card_le_card (t := Ico (w-n) w) ?_).trans ?_
  · intro k h
    obtain ⟨_,a,b⟩ := mem_filter.mp h
    exact mem_Ico.mpr ⟨by omega,a⟩
  rw [Nat.card_Ico]
  omega

def clear (w n : ℕ) (p : ZMod M) := p.val+n < M ∧ (p.val+n < w ∨ w ≤ p.val)

omit [NeZero M] in
theorem clear.mono {w n m : ℕ} {p : ZMod M} (h : clear w n p) (hm : m ≤ n) :
    clear w m p := by unfold clear at *; omega

theorem unclean {w n : ℕ} {p : ZMod M} (h : ¬ clear w n p) :
    1 ≤ hit M n p + hit w n p := by
  have a := p.val_lt
  unfold clear at h
  unfold hit
  split_ifs <;> norm_num
  omega

def ramp (w : ℕ) (A v : ℝ) (p : ZMod M) := (if p.val < w then A else 0) - v*p.val

theorem ramp_bound (w : ℕ) (A v : ℝ) (p : ZMod M) : |ramp w A v p| ≤ |A| + |v| *M := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split <;> simp
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.val)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.val_lt.le) (abs_nonneg _)

theorem ramp_step (w : ℕ) (A v : ℝ) {n : ℕ} {p : ZMod M} (h : clear w n p) :
    ramp w A v (p+(n:ZMod M)) = ramp w A v p - v*n := by
  have e : (p+(n:ZMod M)).val = p.val+n := by
    rw [← ZMod.val_natCast_of_lt h.1,Nat.cast_add,ZMod.natCast_zmod_val]
  have k : p.val + n < w ↔ p.val < w := by unfold clear at h; omega
  rw [ramp,ramp,e,if_congr k rfl rfl,Nat.cast_add]
  ring

def washed (w l : ℕ) (A v : ℝ) (p : ZMod M) := running l 1 (ramp w A v) p

theorem washed_step {l : ℕ} (hl : 0 < l) (w : ℕ) (A v : ℝ) {n : ℕ} {p : ZMod M}
    (h : clear w (n+l) p) : washed w l A v (p+(n:ZMod M)) = washed w l A v p - v*n := by
  unfold washed running
  conv_rhs => rhs; rw [← expect_const (nonempty_range_iff.mpr hl.ne') (v*n)]
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun i hi => ?_
  have a := mem_range.mp hi
  rw [nsmul_eq_mul,mul_one,add_assoc,← Nat.cast_add,
    ramp_step w A v (h.mono (show n+i ≤ n+l by omega)),ramp_step w A v (h.mono
      (show i ≤ n+l by omega)),Nat.cast_add]
  ring

end
end DiamondDimerizationEntropy.Slow
