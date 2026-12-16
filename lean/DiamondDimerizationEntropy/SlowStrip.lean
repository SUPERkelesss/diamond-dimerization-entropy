module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowStrip.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowVary
public import DiamondDimerizationEntropy.LocalBudget

/-! Whole-block strips have exact area and deviation, and only two endpoints contribute to the variation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open scoped BigOperators
noncomputable section

variable {L N i m k l p j : ℕ} [NeZero L] [NeZero N] {b : ZMod L → ℝ} {v : Space L N → ℝ}
  {κ ι δ a c g B : ℝ}

def strip (N : ℕ) [NeZero N] (i m : ℕ) (y : ZMod (L*N)) :=
  if i ≤ (band N y).val ∧ (band N y).val < i+m then (1:ℝ) else 0

omit [NeZero L] in
theorem strip_binary (i m : ℕ) : Binary (strip (L := L) N i m) := by
  intro y
  unfold strip
  split <;> simp

theorem strip_tiled (i m : ℕ) : Tiled N (strip (L := L) N i m) := by
  intro y z h
  change band N y.2 = band N z.2 at h
  simp only [vertical,strip,h]

theorem band_lt (y : ZMod (L*N)) (i : ℕ) :
    (band N y).val < i ↔ y.val < i*N := by
  have h := (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr y.val_lt
  rw [band,ZMod.val_natCast_of_lt h,Nat.div_lt_iff_lt_mul (NeZero.pos N)]

theorem strip_interval {y : ZMod (L*N)} (h : strip N i m y ≠ 0) :
    i*N ≤ y.val ∧ y.val < (i+m)*N := by
  rw [strip] at h
  split at h
  next e =>
    exact ⟨not_lt.mp (fun a => e.1.not_gt ((band_lt y _).mpr a)),(band_lt y _).mp e.2⟩
  contradiction

theorem strip_ramp (i m : ℕ) :
    strip (L := L) N i m = ramp ((i+m)*N) 1 0 - ramp (i*N) 1 0 := by
  funext y
  simp only [strip,Pi.sub_apply,ramp,← band_lt,zero_mul,sub_zero]
  split_ifs <;> first | norm_num1; done | omega

theorem strip_gap (i m : ℕ) :
    gap (slide 1 (strip (L := L) N i m)) (strip N i m) ≤ 8/↑(L*N) := by
  have aux (w : ℕ) : gap (slide (1:ZMod (L*N)) (ramp w 1 0)) (ramp w 1 0) ≤
      4*(1/↑(L*N)) := by
    simpa using ramp_shift (M := L*N) (w := w) (A := 1) (v := 0) 1
  rw [strip_ramp]
  refine le_trans ?_ ((add_le_add (aux ((i+m)*N)) (aux (i*N))).trans_eq (by ring))
  rw [gap,gap,gap,← expect_add_distrib]
  apply expect_le_expect
  intro y _
  simp only [slide,Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem strip_integral (h : i+m ≤ L) (hm : 0 < m) (f : ZMod L → ℝ) :
    (𝔼 y : ZMod (L*N), strip N i m y*f (band N y)) =
      (m:ℝ)/L * running m 1 f i := by
  have a : (𝔼 y : ZMod (L*N), strip N i m y*f (band N y)) =
      Fast.primitive f (i+m)-Fast.primitive f i := by
    rw [pack_avg,Fast.primitive,Fast.primitive,dot,dot,← expect_sub_distrib]
    refine expect_congr rfl fun x _ => ?_
    simp only [strip,band_pack,Fintype.expect_const,Fast.test,ramp,zero_mul,sub_zero]
    split_ifs <;> first | simp; done | exfalso; omega
  rw [a,Fast.primitive_eq f h,Fast.primitive_eq f ((Nat.le_add_right i m).trans h),
    sum_range_add,← sub_div,add_sub_cancel_left,running,expect_eq_sum_div_card,card_range]
  simp only [nsmul_eq_mul,mul_one,Nat.cast_add]
  have := res_pos L
  have : 0 < (m:ℝ) := by positivity
  field_simp

theorem strip_area (h : i+m ≤ L) (hm : 0 < m) :
    area (strip (L := L) N i m) = (m:ℝ)/L := by
  simpa only [Localize.area,running,mul_one,expect_const (nonempty_range_iff.mpr hm.ne')] using
    strip_integral (N := N) h hm (fun _ => 1)

theorem strip_deviation (h : i+m ≤ L) (hm : 0 < m) (v : Space L N → ℝ) :
    deviation (strip N i m) (coarse v) (profile v i) =
      (m:ℝ)/L * oscillation m (profile v) i := by
  simpa only [deviation,coarse,oscillation,running,nsmul_eq_mul,mul_one] using
    strip_integral (N := N) h hm (fun y => |profile v y-profile v i|)

end
end DiamondDimerizationEntropy.Slow
