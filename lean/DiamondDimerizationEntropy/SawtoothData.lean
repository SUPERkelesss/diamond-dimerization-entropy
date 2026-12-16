module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SawtoothData.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SawtoothOrder

public section
namespace DiamondDimerizationEntropy.SawtoothOrder
open Set

variable {B : ℝ} (hB : 0 < B) (hC : B < 1/2)
include hB hC

theorem bottom_add_int (x : ℝ) (k : ℤ) :
    bottom B (x+k) = bottom B x + B*k := by
  have hk (n : ℤ) : d B n ≤ 0 := by simpa [cost] using d_le hB hC n n
  have up := (subadditive hB hC x k).trans (add_le_add_right (hk k) _)
  have lo := subadditive hB hC (x+k) (-k : ℤ)
  rw [Int.cast_neg, add_neg_cancel_right] at lo
  have hn := hk (-k)
  rw [Int.cast_neg] at hn
  unfold bottom
  linarith

theorem bottom_period (x : ℝ) : bottom B (x+1) = bottom B x + B := by
  simpa using bottom_add_int hB hC x 1

theorem bottom_increment (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ bottom B y - bottom B x ∧ bottom B y - bottom B x ≤ (y-x)/2 := by
  have p := subadditive hB hC (y-x) x
  have q := subadditive hB hC (x-y) y
  rw [sub_add_cancel] at p q
  have hp := d_le hB hC (y-x) 0
  have hq := d_le hB hC (x-y) 0
  simp only [cost, Int.cast_zero, sub_zero, zero_sub, neg_sub,
    max_eq_left (sub_nonneg.mpr hxy), max_eq_right (sub_nonpos.mpr hxy)] at hp hq
  unfold bottom
  constructor <;> linarith

theorem bottom_formula {x : ℝ} (hx : x ∈ Icc (-2*B) (1-2*B)) :
    bottom B x = min (x/2) 0 := by
  have hzero : bottom B 0 = 0 := by
    simpa using local_formula hB hC (x := 0)
      (by rw [abs_zero]; exact lt_min hB (sub_pos.mpr hC))
  have ends := bottom_period hB hC (-2*B)
  have hd : d B (-2*B) ≥ B * (-2*B+1) := by
    apply le_ciInf
    intro k
    unfold cost
    rcases le_or_gt 0 k with hk | hk
    · have he : 2*B ≤ max ((k : ℝ)- -2*B) 0 :=
        le_max_of_le_left (by linarith [show (0:ℝ) ≤ k by exact_mod_cast hk])
      linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hC.le),
        mul_nonneg hB.le (le_max_right (-2*B-(k : ℝ)) 0)]
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have he : -2*B+1 ≤ max (-2*B-k) 0 := le_max_of_le_left (by linarith)
      linarith [mul_le_mul_of_nonneg_left he hB.le,
        mul_nonneg (sub_nonneg.mpr hC.le) (le_max_right ((k : ℝ)- -2*B) 0)]
  have left : bottom B (-2*B) ≤ -B := by unfold bottom; linarith
  rcases le_total x 0 with h | h
  · rw [min_eq_left (by linarith : x/2 ≤ 0)]
    linarith [(bottom_increment hB hC _ _ hx.1).2, (bottom_increment hB hC _ _ h).2]
  · rw [min_eq_right (by linarith : 0 ≤ x/2)]
    linarith [(bottom_increment hB hC _ _ h).1,
      (bottom_increment hB hC x (-2*B+1) (by linarith [hx.2])).1]

theorem bottom_symm (x : ℝ) : bottom B (-2*B-x) = -B - bottom B x := by
  let k := ⌊x+2*B⌋
  let t := x - k
  have lo : -2*B ≤ t := by unfold t k; linarith [Int.floor_le (x+2*B)]
  have hi : t ≤ 1-2*B := by unfold t k; linarith [Int.lt_floor_add_one (x+2*B)]
  have eq : bottom B (-2*B-t) = -B - bottom B t := by
    rw [bottom_formula hB hC ⟨lo,hi⟩]
    rcases le_total t 0 with h | h
    · rw [bottom_formula hB hC (x := -2*B-t) (by constructor <;> linarith),
        min_eq_left (by linarith : (-2*B-t)/2 ≤ 0), min_eq_left (by linarith : t/2 ≤ 0)]
      ring
    · have g := bottom_period hB hC (-2*B-t)
      rw [bottom_formula hB hC (x := -2*B-t+1) (by constructor <;> linarith),
        min_eq_right (by linarith : 0 ≤ (-2*B-t+1)/2)] at g
      rw [min_eq_right (by linarith : 0 ≤ t/2)]
      linarith
  have e := bottom_add_int hB hC (-2*B-x) k
  rw [show -2*B-x+k = -2*B-t by unfold t; ring, eq] at e
  have g := bottom_add_int hB hC t k
  rw [show t+k = x by unfold t; ring] at g
  linarith

end DiamondDimerizationEntropy.SawtoothOrder
