module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshRadius.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshApprox

/-! Smoothing radii comparable to a small, fixed fraction of the
short period. The estimates hold for all sufficiently large periods,
without requiring divisibility by the radius. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Filter Topology Prism
noncomputable section

def cap (L k : ℕ) := (4:ℝ)*L*k*k

theorem radius {N k : ℕ} (hk : 0 < k) (hn : k ≤ N) :
    0 < N/k ∧ N/k ≤ N ∧ (↑(N/k):ℝ)*k ≤ N ∧
      (N:ℝ) ≤ 2*↑(N/k)*k := by
  have e : 0 < N/k := Nat.div_pos hn hk
  refine ⟨e,Nat.div_le_self _ _,by exact_mod_cast Nat.div_mul_le_self N k,?_⟩
  have a := Nat.mod_add_div N k
  have b := Nat.mod_lt N hk
  have c : k ≤ N/k*k := Nat.le_mul_of_pos_left _ e
  rw [Nat.mul_comm k] at a
  exact_mod_cast (show N ≤ 2*(N/k)*k by rw [Nat.mul_assoc]; omega)

theorem height_le (L : ℕ) {N k : ℕ} (hk : 0 < k) (hn : k ≤ N) :
    height N (L*N) (N/k) ≤ cap L k := by
  obtain ⟨a,_,_,b⟩ := radius hk hn
  rw [height,cap,Nat.cast_mul,div_le_iff₀ (by positivity)]
  have c := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) N) b
  linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) L)]

theorem kernel_small (L : ℕ) {k : ℕ} (hk : 0 < k) {D r : ℝ}
    (hd : 0 < D) (hr : 0 < r) :
    ∀ᶠ N in atTop, D*(height N (L*N) (N/k)/(↑(N/k):ℝ)) ≤ r := by
  obtain ⟨w,hw⟩ := exists_nat_gt (D*cap L k / r)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (w*k)] with N hn ht
  have a := (radius hk hn).1
  have b : (w:ℝ) ≤ ↑(N/k) := by exact_mod_cast (Nat.le_div_iff_mul_le hk).mpr ht
  have e := (div_lt_iff₀ hr).mp (hw.trans_le b)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (↑(N/k):ℝ)),mul_comm r]
  exact (mul_le_mul_of_nonneg_left (height_le L hk hn) hd.le).trans e.le

theorem choose_radius {C η : ℝ} (hc : 0 ≤ C) (he : 0 < η) :
    ∃ k : ℕ, 0 < k ∧ ∀ N ≥ k, (4*(↑(N/k):ℝ)+1)*C ≤ N*η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (5*C/η)
  have p : 0 < k := by exact_mod_cast (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 5*C/η) hk)
  refine ⟨k,p,fun N hn => ?_⟩
  obtain ⟨a,_,b,_⟩ := radius p hn
  have t : (1:ℝ) ≤ ↑(N/k) := by exact_mod_cast a
  have u := (div_lt_iff₀ he).mp hk
  linarith only [mul_le_mul_of_nonneg_right t hc,
    mul_le_mul_of_nonneg_right b he.le,
    mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg (α := ℝ) (N/k))]

end
end DiamondDimerizationEntropy.Mesh
