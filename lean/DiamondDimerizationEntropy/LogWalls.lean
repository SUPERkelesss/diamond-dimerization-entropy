module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogWalls.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogGeometry
import Mathlib.Tactic.Linarith

/-! Coercivity and vertical placement of a wall in log coordinates. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogWalls
open MeasureTheory Real Set LogGeometry
noncomputable section

def wall (δ M : ℝ) (x : P) := -M + exp x.2 * (δ*|x.1|+δ)

theorem bounded {δ M c : ℝ} (hd : 0 < δ) (hm : 0 < M) (hc : 0 < c) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : P, c ≤ exp x.2 → wall δ M x ≤ 0 →
      x.1 ∈ Icc (-R) R ∧ x.2 ∈ Icc (-R) R := by
  let R := max 1 (max (M/(c*δ)) (max (-log c) (log (M/δ))))
  refine ⟨R,le_max_left _ _,?_⟩
  intro x he hw
  have hR : max (M/(c*δ)) (max (-log c) (log (M/δ))) ≤ R := le_max_right _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hR
  obtain ⟨hl,hu⟩ := max_le_iff.mp h₂
  unfold wall at hw
  have ha := mul_nonneg hd.le (abs_nonneg x.1)
  have h₃ : |x.1| ≤ M/(c*δ) := by
    apply (le_div_iff₀ (mul_pos hc hd)).mpr
    linarith [mul_le_mul_of_nonneg_right he ha, mul_pos (exp_pos x.2) hd]
  have h₄ : exp x.2 ≤ M/δ := by
    apply (le_div_iff₀ hd).mpr
    linarith [mul_nonneg (exp_pos x.2).le ha]
  exact ⟨abs_le.mp (h₃.trans h₁),
    (neg_le.mp hl).trans ((log_le_iff_le_exp hc).mpr he),
    ((le_log_iff_exp_le (div_pos hm hd)).mpr h₄).trans hu⟩

theorem below {h : ℝ → ℝ} (ch : Continuous h) (u v : ℝ) {δ : ℝ} (_hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : P, x.1 ∈ Icc u v → x.2 ∈ Icc (0 : ℝ) 1 →
      wall δ M x < exp x.2 * h x.1 := by
  let g : P → ℝ := fun x => exp x.2 * (δ*|x.1|+δ) - exp x.2 * h x.1
  have cg : Continuous g := by unfold g; fun_prop
  have hk : IsCompact (Icc u v ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N,hN⟩ := hk.exists_bound_of_continuousOn cg.continuousOn
  refine ⟨|N|+1,by linarith [abs_nonneg N],?_⟩
  intro x hx hy
  have le := hN x ⟨hx,hy⟩
  rw [Real.norm_eq_abs] at le
  have he := (le_abs_self _).trans (le.trans (le_abs_self N))
  unfold g at he
  unfold wall
  linarith

end
end DiamondDimerizationEntropy.LogWalls
