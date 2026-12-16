module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogError.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ZeroPrimitive
public import DiamondDimerizationEntropy.LogCutoff
public import DiamondDimerizationEntropy.AngularPenalty
public import DiamondDimerizationEntropy.SlabPenalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error of a centered angular test with a logarithmic cutoff. -/

@[expose] public section
namespace DiamondDimerizationEntropy.LogError
open Real Set MeasureTheory ZeroPrimitive LogCutoff SlabPenalty
noncomputable section

def lift (u v : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (exp (-2*x.2) * chi n x.2 * centered u v f x.1,
   exp (-2*x.2) * (chi n x.2 * (x.1 * centered u v f x.1 + test u v f x.1) -
     slope n x.2 * test u v f x.1))

theorem estimate {u v a : ℝ} (huv : u < v) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ f w : ℝ → ℝ, Measurable f →
      (∀ s ∈ Icc u v, |f s| ≤ 2*a) → ∀ M : ℝ, 0 ≤ M →
      |∫ s in Icc u v, f s| ≤ M →
      (∀ s ∈ Icc u v, |w s - AngularPrimitive.primitive u f s| ≤ M) →
      ∀ (n : ℕ) (k : Fin (n+2)) (x : ℝ × ℝ), x.1 ∈ Icc u v → unitBand k x.2 →
      |slope n x.2| ≤ edge n k →
      ‖lift u v n f x - (exp (-2*x.2)*chi n x.2) •
          (f x.1,x.1*f x.1+w x.1)‖ ≤ exp (-2*(k.val:ℝ))*C*(M+edge n k) := by
  have hp := sub_pos.mpr huv
  let B := 1 + 3*|u| + 2*|v|
  let T := 2*(2*a)*(v-u)
  let C := 1 + B/(v-u) + T
  have hb : 1 ≤ B := by unfold B; linarith [abs_nonneg u, abs_nonneg v]
  have ht : 0 ≤ T := by unfold T; positivity
  have hd : 0 ≤ B/(v-u) := div_nonneg (by linarith) hp.le
  have hc : 0 < C := by unfold C; linarith
  refine ⟨C,hc,?_⟩
  intro f w mf hf M hM hi hw n k x hx hk hs
  have he : 0 ≤ edge n k := (abs_nonneg _).trans hs
  have hexp : exp (-2*x.2) ≤ exp (-2*(k.val:ℝ)) := exp_le_exp.mpr (by linarith [hk.1])
  have hm : |mean u v f| ≤ M/(v-u) := by
    rw [mean, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hi hp.le
  have hchi : |chi n x.2| ≤ 1 := by rw [abs_of_nonneg (nonneg _ _)]; exact le_one _ _
  have hm' : B*|mean u v f| ≤ B/(v-u)*M := by
    exact (mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ B)).trans (le_of_eq (by ring))
  have hmax : M + B*|mean u v f| + edge n k*T ≤ C*(M+edge n k) := by
    unfold C
    linarith only [hm', he, mul_nonneg hd he, mul_nonneg ht hM]
  have hscale (y : ℝ) (hy : |y| ≤ M + B*|mean u v f| + edge n k*T) :
      |exp (-2*x.2)*y| ≤ exp (-2*(k.val:ℝ))*C*(M+edge n k) := by
    rw [abs_mul, abs_of_pos (exp_pos _), mul_assoc]
    exact mul_le_mul hexp (hy.trans hmax) (abs_nonneg _) (exp_pos _).le
  have hcent : centered u v f x.1 = f x.1 - mean u v f := indicator_of_mem hx _
  have htest := ZeroPrimitive.eq_on mf hf hx
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    lift, Real.norm_eq_abs, hcent]
  apply max_le
  · rw [show exp (-2*x.2)*chi n x.2*(f x.1 - mean u v f) -
        exp (-2*x.2)*chi n x.2*f x.1 = exp (-2*x.2)*(chi n x.2 * -mean u v f) by ring]
    apply hscale
    rw [abs_mul, abs_neg]
    linarith only [hM, mul_nonneg he ht,
      mul_le_mul_of_nonneg_right (hchi.trans hb) (abs_nonneg (mean u v f))]
  · let d := AngularPrimitive.primitive u f x.1 - w x.1 - (2*x.1-u)*mean u v f
    have hy : x.1*(f x.1-mean u v f) + test u v f x.1 - (x.1*f x.1+w x.1) = d := by
      rw [htest]
      unfold d
      ring
    have hd' : |d| ≤ M + B*|mean u v f| := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_sub_comm]; exact hw x.1 hx
      · rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        unfold B
        apply abs_le.mpr
        constructor <;> linarith [hx.1, hx.2, le_abs_self u, neg_le_abs u, le_abs_self v,
          abs_nonneg u, abs_nonneg v]
    rw [mul_assoc (exp (-2*x.2)) (chi n x.2), ← mul_sub,
      sub_right_comm, ← mul_sub, hy]
    apply hscale
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hchi).trans hd'
    · rw [abs_mul]
      exact mul_le_mul hs (ZeroPrimitive.bound huv mf hf (by positivity) _) (abs_nonneg _) he

end
end DiamondDimerizationEntropy.LogError
