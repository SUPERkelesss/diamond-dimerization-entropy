module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalLeak.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalTake
public import DiamondDimerizationEntropy.LocalBlend

/-! The sum of the boundary leakage through a given depth repairs the scalar divergence exactly. A constant offset fixes its conserved mean. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T t : ℕ} [NeZero N] [NeZero M] {σ : ℕ → Bool}
  {U : Flow (Rect N M)} {w : ZMod M → ℝ} {B δ r : ℝ}

def offset (w : ZMod M → ℝ) (U : Flow (Rect N M)) (B : ℝ) (k : ℕ) (x : ZMod N) :=
  (B - 𝔼 i, across w (U.b 0) i) + ∑ j ∈ range k, across w (diff (north N M) (U.q j)) x

def back (w : ZMod M → ℝ) (U : Flow (Rect N M)) (B r : ℝ) : Flow (ZMod N) where
  b k x := B + (1-r)*offset w U B k x/r
  j := 0
  q := 0

def repair (w : ZMod M → ℝ) (U : Flow (Rect N M)) (B r : ℝ) :=
  blend r (sectionFlow w U) (back w U B r)

theorem repair_mean (w : ZMod M → ℝ) (U : Flow (Rect N M)) (B : ℝ) (hr : 0 < r) :
    (𝔼 x, (repair w U B r).b 0 x) = B := by
  simp only [repair,blend,chord,back,offset,sectionFlow,range_zero,sum_empty,add_zero,
    expect_add_distrib,← mul_expect,Fintype.expect_const]
  field_simp
  ring

theorem repair_div (u : U.Div (east N M) (north N M) 1 T)
    (w : ZMod M → ℝ) (B : ℝ) (hr : 0 < r) :
    (repair w U B r).Div 1 0 1 T := by
  intro k hk x
  simp only [repair,blend,chord,section_div U w u hk,back,offset,sum_range_succ,
    Pi.zero_apply,mul_zero,add_zero,diff,sub_zero,sub_self,one_mul]
  field_simp
  ring

theorem offset_bound (a : Region w) (u : U.Admits σ T)
    (d : deviation w (meanX (U.b 0)) B ≤ area w*(4*δ))
    (p : t*gap (slide 1 w) w ≤ area w*δ)
    {k : ℕ} (hk : k ≤ t) (h : t ≤ T) (x) : |offset w U B k x| ≤ 5*δ := by
  have e := (a.signed (U.b 0) B).trans d
  rw [abs_sub_comm] at e
  have c : area w * |∑ j ∈ range k, across w (diff (north N M) (U.q j)) x| ≤ area w*δ := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) a.pos.le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (g := fun _ => gap (slide 1 w) w) (fun i hi =>
      leakage a (fun z => (u.bounds ((mem_range.mp hi).trans_le (hk.trans h)) z).2.2) x)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (gap_nonneg _ _)).trans p
  apply (abs_add_le _ _).trans
  apply (mul_le_mul_iff_right₀ a.pos).mp
  rw [mul_add]
  linarith only [e,c]

theorem back_bound (hr : 0 < r) (hr' : r ≤ 1) (hb : |B| ≤ 1/4-r)
    (e : 5*δ ≤ r^2) {k : ℕ} {x} (d : |offset w U B k x| ≤ 5*δ) :
    |(back w U B r).b k x| ≤ 1/4 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos hr,abs_of_nonneg (sub_nonneg.mpr hr')]
  have p := (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr.le)).trans (d.trans e)
  have q := (div_le_iff₀ hr).mpr (p.trans_eq (sq r))
  linarith only [hb,q]

end
end DiamondDimerizationEntropy.Localize
