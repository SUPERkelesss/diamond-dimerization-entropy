module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalOverhead.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalMaskLoss
public import DiamondDimerizationEntropy.LocalPaste

/-! The entropy error is charged only to sites reached by the cutoff or its backward difference. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {M m : ℕ} {w χ : ZMod M → ℝ} {r : ℝ}

theorem visits (a : Binary w) {p : ZMod M} {i : ℕ} (h : i < m) (v : w (p+i) ≠ 0) :
    1 ≤ w p + ∑ j ∈ range m, |w (p+j+1)-w (p+j)| := by
  have e := sum_range_sub (fun k : ℕ => w (p+k)) i
  rw [(a _).resolve_left v] at e
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero] at e
  have s := (le_abs_self _).trans (abs_sum_le_sum_abs (fun j : ℕ => w (p+j+1)-w (p+j)) (range i))
  rw [e] at s
  linarith only [s.trans (sum_le_sum_of_subset_of_nonneg (range_mono h.le)
    fun j _ _ => abs_nonneg _)]

theorem used_bound (a : Binary w) (m : ℕ) (K B : ℝ) (b : ZMod M → ℝ) (p) :
    used (mask m K B w b) p ≤ w p + ∑ j ∈ range m, |w (p+j+1)-w (p+j)| := by
  rw [used]
  split
  · exact add_nonneg (a.pos p) (sum_nonneg fun _ _ => abs_nonneg _)
  next ne =>
    by_contra! h
    have e : running m 1 w p = 0 := by
      simp only [running,nsmul_eq_mul,mul_one]
      exact expect_eq_zero fun i hi => by
        by_contra v
        exact h.not_ge (visits a (mem_range.mp hi) v)
    apply ne
    rw [mask,level,gate,e,min_eq_left (le_max_right _ _)]
    norm_num

variable [NeZero M]

theorem overhead_eq (χ : ZMod M → ℝ) (r : ℝ) :
    overhead χ r = 2*(𝔼 y, used χ y)*(r*bulkP 0) := by
  have h : (𝔼 y, used χ (y-1)) = 𝔼 y, used χ y :=
    Fintype.expect_equiv (Equiv.subRight 1) _ _ (fun y => rfl)
  simp only [overhead,fee,← expect_mul,expect_add_distrib,h,two_mul]

theorem mask_overhead (a : Binary w) (m : ℕ) (K B : ℝ) (b : ZMod M → ℝ) (hr : 0 ≤ r) :
    overhead (mask m K B w b) r ≤ 2*((𝔼 y, w y) + m*gap (slide 1 w) w)*(r*bulkP 0) := by
  rw [overhead_eq]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hr bulk_nonneg)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (expect_le_expect fun p _ => used_bound a m K B b p).trans_eq ?_
  rw [expect_add_distrib,expect_sum_comm]
  have e (i : ℕ) : (𝔼 p, |w (p+i+1)-w (p+i)|) = gap (slide 1 w) w :=
    slide_mean (i:ZMod M) (fun z => |w (z+1)-w z|)
  simp only [e,sum_const,card_range,nsmul_eq_mul]

end
end DiamondDimerizationEntropy.Localize
