module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairScale.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairCarve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
noncomputable section

def slack (R H L n : ℕ) (t : ℝ) :=
  (2*(L:ℝ)+8*H)/n + (16*L+8*H)/(2*(R:ℝ)+1)+t

theorem choose_aspect {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ k : ℕ, 1944 ≤ k ∧ 2 ≤ k*δ ∧ ∀ L M : ℕ, ∃ j R : ℕ, M ≤ j ∧ 1 ≤ j ∧
      depth j ≤ R ∧ 2*R+1 ≤ k*j ∧ 2*L ≤ R ∧ ∃ N : ℕ, ∀ n ≥ N,
        L < 2*n ∧ 0 < n ∧ slack R (depth j) L n ε ≤ 3*ε := by
  obtain ⟨u,hu⟩ := exists_nat_gt (84/ε)
  obtain ⟨v,hv⟩ := exists_nat_gt (2/δ)
  let A := u+19
  let k := 1944+2*A+v
  have wide : 2 ≤ (k:ℝ)*δ := (div_le_iff₀ hd).mp (by
    exact hv.le.trans (Nat.cast_le.mpr (by unfold k; omega)))
  refine ⟨k,by unfold k; omega,wide,fun L M => ?_⟩
  let j := L+M+1
  have hj : 1 ≤ j := by unfold j; omega
  have hL : L ≤ j := by unfold j; omega
  have dep : depth j ≤ 19*j := by unfold depth; omega
  have hr := dep.trans (Nat.mul_le_mul_right j (show 19 ≤ A by unfold A; omega))
  have size : 2*(A*j)+1 ≤ k*j := by
    have b := Nat.mul_le_mul_right j (show 2*A+1 ≤ k by unfold k; omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at b
    omega
  refine ⟨j,A*j,by unfold j; omega,hj,hr,size,?_,?_⟩
  · exact Nat.mul_le_mul (by unfold A; omega) hL
  have hor : (16*(L:ℝ)+8*depth j)/(2*((A*j:ℕ):ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity), Nat.cast_mul]
    have low : 84 ≤ (A:ℝ)*ε := (div_le_iff₀ he).mp
      (hu.le.trans (Nat.cast_le.mpr (by unfold A; omega)))
    have d : (depth j:ℝ) ≤ 19*j := by exact_mod_cast dep
    linarith only [(Nat.cast_le.mpr hL : (L:ℝ) ≤ j),d,
      mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) j),he]
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*(L:ℝ)+8*depth j)/ε)
  refine ⟨N+L+1,fun n hn => ⟨by omega,by omega,?_⟩⟩
  have ver : (2*(L:ℝ)+8*depth j)/n ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm ε]
    exact (div_le_iff₀ he).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
  unfold slack
  linarith only [hor,ver]

theorem mass_coeff {j R k : ℕ} (hj : 1 ≤ j) (h : 2*R+1 ≤ k*j) {r : ℝ} (hr : 0 < r) :
    (4*(R:ℝ)+1)^3 / (r*j^3) ≤ (2*(k:ℝ))^3 / r := by
  have jp : 0 < j := hj
  have e : 4*(R:ℝ)+1 ≤ 2*k*j := by
    exact_mod_cast (show 4*R+1 ≤ 2*k*j by rw [Nat.mul_assoc]; omega)
  rw [mul_comm r,← div_div,div_le_div_iff_of_pos_right hr]
  exact (div_le_iff₀ (by positivity)).mpr (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e _)

end
end DiamondDimerizationEntropy.PairGraph
