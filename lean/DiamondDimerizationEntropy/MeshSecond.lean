module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSecond.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshTranslate

/-! An even running average loses second order in its radius when
applied to data which have already been averaged once. The estimate
uses the integrated first difference of the original data. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x : G} {f : G → ℝ} {m l : ℕ}

theorem run_diff (m : ℕ) (x : G) (f : G → ℝ) (p : G) :
    running m x f (p+x)-running m x f p = (f (p+m • x)-f p)/m := by
  rw [running,running,← expect_sub_distrib,expect_eq_sum_div_card,card_range]
  congr 1
  simpa only [succ_nsmul,← add_assoc,zero_smul,add_zero,add_right_comm p x] using
    sum_range_sub (fun i => f (p+i • x)) m

def symmetric (m : ℕ) (x : G) (f : G → ℝ) :=
  chord (1/2) (running m x f) (running m (-x) f)

variable [Fintype G]

theorem run_lip_mean (l : ℕ) (x : G) (f : G → ℝ) :
    gap (slide x (running l x f)) (running l x f) ≤ 2*(𝔼 p, |f p|)/l := by
  simp only [gap,slide,run_diff,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l),← expect_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (expect_le_expect fun p _ => abs_sub (f (p+l • x)) (f p)).trans_eq ?_
  rw [expect_add_distrib,slide_mean (l • x) (fun z => |f z|)]
  ring

theorem second_mean (l : ℕ) (x : G) (f : G → ℝ) (n : ℕ) :
    (𝔼 p, |running l x f (p+n • x) + running l x f (p+n • (-x)) -
      2*running l x f p|) ≤ (n:ℝ)*(2*gap (slide (n • x) f) f/l) := by
  let v := slide (n • x) f - f
  let u := running l x f
  have h := (slide_steps x (running l x v) n).trans
    (mul_le_mul_of_nonneg_left (run_lip_mean l x v) (Nat.cast_nonneg _))
  have e : running l x v = slide (n • x) u - u := by
    rw [show u = _ from rfl,slide_running]
    funext p
    simp only [v,u,running,Pi.sub_apply,expect_sub_distrib]
  rw [e,gap,← slide_mean (n • (-x))] at h
  refine le_trans ?_ h
  refine expect_le_expect fun p _ => ?_
  simp only [slide,Pi.sub_apply,smul_neg,neg_add_cancel_right,u]
  ring_nf
  exact le_rfl

theorem symmetric_error (hl : 0 < l) (hm : 0 < m) (x : G) (f : G → ℝ) {C : ℝ}
    (b : gap (slide x f) f ≤ C) :
    gap (symmetric m x (running l x f)) (running l x f) ≤ m*m*C/l := by
  have h : 0 ≤ C := (gap_nonneg _ _).trans b
  let u := running l x f
  have ne := nonempty_range_iff.mpr hm.ne'
  have e (p) : symmetric m x u p - u p =
      𝔼 n ∈ range m, (u (p+n • x)+u (p+n • (-x))-2*u p)/2 := by
    simp only [symmetric,chord,running,← expect_div,expect_sub_distrib,
      expect_add_distrib,expect_const ne]
    ring
  rw [gap]
  simp only [show running l x f = u from rfl,e]
  refine (expect_le_expect (fun _ _ => abs_expect_le _ _)).trans ?_
  rw [expect_comm]
  refine expect_le ne fun n hn => ?_
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← expect_div]
  have step := (slide_steps x f n).trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
  have t := (second_mean l x f n).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left step (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have q : (n:ℝ) ≤ m := Nat.cast_le.mpr (mem_range.mp hn).le
  refine (div_le_div_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have i := mul_le_mul_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) q) h
  field_simp
  linarith only [i]

end
end DiamondDimerizationEntropy.Mesh
