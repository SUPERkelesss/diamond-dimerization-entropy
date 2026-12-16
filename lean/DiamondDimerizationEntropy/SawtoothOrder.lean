module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SawtoothOrder.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.CornerScaling
public import Mathlib.Tactic.Ring

/-! Sawtooth trace and divisibility comparison in PC §5. The comparison
principle on a common period is separated from the scalar calculation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SawtoothOrder
open CornerScaling
noncomputable section

def cost (B x : ℝ) (k : ℤ) : ℝ :=
  B * max (x-k) 0 + (1/2-B) * max (k-x) 0

def d (B x : ℝ) := ⨅ k : ℤ, cost B x k
def bottom (B x : ℝ) := B*x - d B x

variable {B : ℝ} (hB : 0 < B) (hC : B < 1/2)

include hB hC

theorem d_le (x : ℝ) (k : ℤ) : d B x ≤ cost B x k := by
  apply ciInf_le _ k
  refine ⟨0, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact add_nonneg (mul_nonneg hB.le (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr hC.le) (le_max_right _ _))

theorem subadditive (x y : ℝ) : d B (x+y) ≤ d B x + d B y := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  rw [sub_le_iff_le_add, add_comm (cost B x i), ← sub_le_iff_le_add]
  apply le_ciInf
  intro j
  rw [sub_le_iff_le_add]
  apply (d_le hB hC _ (i+j)).trans
  unfold cost
  rw [Int.cast_add]
  have plus (a b c : ℝ) (he : c = a + b) :
      max c 0 ≤ max a 0 + max b 0 := by
    rw [he]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have p := mul_le_mul_of_nonneg_left
    (plus (x-i) (y-j) (x+y-(i+j : ℝ)) (by ring)) hB.le
  have q := mul_le_mul_of_nonneg_left
    (plus (i-x) (j-y) ((i+j : ℝ)-(x+y)) (by ring)) (sub_nonneg.mpr hC.le)
  linarith only [p,q]

theorem local_formula {x : ℝ} (hx : |x| < min B (1/2-B)) :
    bottom B x = min (x/2) 0 := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have lo := (abs_lt.mp h₁).1
  have hi := (abs_lt.mp h₂).2
  have hcost : cost B x 0 ≤ |x| / 2 := by
    simp only [cost, Int.cast_zero, sub_zero, zero_sub]
    rcases le_total 0 x with he|he
    · rw [max_eq_left he, max_eq_right (neg_nonpos.mpr he), abs_of_nonneg he]
      nlinarith
    · rw [max_eq_right he, max_eq_left (neg_nonneg.mpr he), abs_of_nonpos he]
      nlinarith
  have eq : d B x = cost B x 0 := by
    apply le_antisymm (d_le hB hC x 0)
    apply le_ciInf
    intro k
    rcases lt_trichotomy k 0 with hk|rfl|hk
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have he : 1/2 ≤ max (x-k) 0 := le_max_of_le_left (by linarith)
      unfold cost at hcost ⊢
      linarith [mul_le_mul_of_nonneg_left he hB.le,
        mul_nonneg (sub_nonneg.mpr hC.le) (le_max_right ((k : ℝ)-x) 0)]
    · exact le_rfl
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have he : 1/2 ≤ max (k-x) 0 := le_max_of_le_left (by linarith)
      unfold cost at hcost ⊢
      linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hC.le),
        mul_nonneg hB.le (le_max_right (x-(k : ℝ)) 0)]
  rw [bottom, eq]
  simp only [cost, Int.cast_zero, sub_zero, zero_sub]
  rcases le_total 0 x with he|he
  · rw [max_eq_left he, max_eq_right (neg_nonpos.mpr he), min_eq_right (by linarith : 0 ≤ x/2)]
    ring
  · rw [max_eq_right he, max_eq_left (neg_nonneg.mpr he), min_eq_left (by linarith : x/2 ≤ 0)]
    ring

theorem multiples (x : ℝ) (k : ℕ) : d B (k*x) ≤ k * d B x := by
  induction k with
  | zero =>
    simpa [cost] using d_le hB hC 0 0
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (subadditive hB hC _ _).trans (add_le_add_left ih _)

theorem scaled_d (x : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : n ∣ m) :
    n * d B (x/n) ≤ m * d B (x/m) := by
  obtain ⟨k,rfl⟩ := hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_mul_pos_left hm
  have h := multiples hB hC (x/(n*k : ℝ)) k
  rw [show (k : ℝ)*(x/(n*k : ℝ)) = x/n by field_simp] at h
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hn'.le

theorem ordered_bottom (x : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : n ∣ m) :
    m * bottom B (x/m) ≤ n * bottom B (x/n) := by
  have lin (k : ℕ) (hk : 0 < k) : (k : ℝ) * (B * (x/k)) = B*x := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  unfold bottom
  rw [mul_sub, mul_sub, lin m hm, lin n hn]
  exact sub_le_sub_left (scaled_d hB hC x hn hm hd) _

omit hB hC in
def Comparison (H : Height) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n ∣ m →
    (∀ x, dilation H m x 0 ≤ dilation H n x 0) →
    ∀ x z, 0 ≤ z → dilation H m x z ≤ dilation H n x z

theorem decreasing {H : Height} (ht : ∀ x, H x 0 = bottom B x)
    (hc : Comparison H) : Decreasing H := by
  intro x z hz n m hn hm hd
  refine hc n m hn hm hd ?_ x z hz
  intro y
  simpa only [dilation,zero_div,ht] using
    (show (m : ℝ) * bottom B (y/m) ≤ n * bottom B (y/n) from ordered_bottom hB hC y hn hm hd)

end
end DiamondDimerizationEntropy.SawtoothOrder
