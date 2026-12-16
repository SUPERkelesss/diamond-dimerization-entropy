module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LogTarget.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LogReserve
public import DiamondDimerizationEntropy.LogTrial

/-!
The uncorrected angular trial gives exactly n+1 copies of its one
dimensional energy. All discrepancy is localized to unit log slabs,
where a translated strict trial has a fixed allowance.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.LogTarget
open Set MeasureTheory Real LogGeometry LogReserve LogCutoff SlabIntegral
open AngularPenalty AngularDomination SlabPenalty
noncomputable section

def target (u v : ℝ) (p q : ℝ → ℝ) (y : Change) (x : P) :=
  if x.1 ∈ Icc u v then atSlope p q y x.1 else base p q x

def coef (n : ℕ) (x : P) := exp (-2*x.2)*chi n x.2

def amount (C M δ : ℝ) (n : ℕ) (k : Fin (n+2)) :=
  exp (-2*(k.val:ℝ))*C*(M+edge n k)/δ

variable {a C D u v M δ : ℝ} {p q : ℝ → ℝ} {L : P → ℝ} {y : Change}

theorem amount_nonneg (hc : 0 < C) (hm : 0 ≤ M) (hd : 0 < δ)
    (n : ℕ) (k : Fin (n+2)) : 0 ≤ amount C M δ n k := by
  have he : 0 ≤ edge n k := by unfold edge; split <;> norm_num
  unfold amount
  positivity

theorem coeff (n : ℕ) (x : P) : 0 ≤ coef n x ∧ coef n x ≤ 1 := by
  have h := LogCutoff.nonneg n x.2
  unfold coef
  refine ⟨mul_nonneg (exp_pos _).le h,?_⟩
  by_cases hs : x.2 ∈ Icc (0:ℝ) ((n:ℝ)+2)
  · exact (mul_le_of_le_one_left h (exp_le_one_iff.mpr (by linarith [hs.1]))).trans (le_one n _)
  · rw [chi_outside n _ hs,mul_zero]; exact zero_le_one

theorem integral (n : ℕ) (cost : Cost L D) (mp : Measurable p) (mq : Measurable q)
    (hx : ∀ s ∈ Icc u v, (p s,q s) ∈ AngularCorner.triangle) (hy : admissible u v p q y) :
    let A := fun x : P => weight x*coef n x*(L (target u v p q y x)-L (base p q x))
    Integrable A μ ∧ (∫ x, A x ∂μ) = ((n:ℝ)+1) * energy u v L p q y := by
  intro A
  have eq : A = fun x : P => (Icc u v).indicator (change L p q y) x.1 * chi n x.2 := by
    funext x
    have h : exp (2*x.2) * exp (-2*x.2) = 1 := by
      rw [← exp_add,show 2*x.2 + -2*x.2 = 0 by ring,exp_zero]
    unfold A coef weight
    rw [← mul_assoc,h,one_mul]
    by_cases hs : x.1 ∈ Icc u v
    · simp only [target,ite_eq_left hs,indicator_of_mem hs,base,change,mul_comm]
    · simp [target,hs]
  rw [eq]
  have t := SlabIntegral.product (AngularPenalty.integrable cost mp mq hx hy)
    (LogCutoff.integrable n)
  rw [LogCutoff.integral] at t
  exact t

theorem error (huv : u < v) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Change), Measurable y.1 →
      (∀ s ∈ Icc u v, |y.1 s| ≤ 2*a) → ∀ M : ℝ, 0 ≤ M →
      |∫ s in Icc u v, y.1 s| ≤ M →
      (∀ s ∈ Icc u v, |y.2 s-AngularPrimitive.primitive u y.1 s| ≤ M) →
      ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) (x : P),
        let r := LogError.lift u v n y.1 x - coef n x • (target u v p q y x - base p q x)
        r = 0 ∨ ∃ k : Fin (n+2), band u v k.val x ∧ 0 < amount C M δ n k ∧
          ‖(amount C M δ n k)⁻¹ • r‖ ≤ δ := by
  obtain ⟨C,hc,H⟩ := LogError.estimate huv ha
  refine ⟨C,hc,?_⟩
  intro y mf hf M hm hi hw δ hd n x r
  by_cases hs : x.1 ∈ Icc u v
  · by_cases hl : x.2 ∈ Icc (0:ℝ) ((n:ℝ)+2)
    · obtain ⟨k,hk,he⟩ := SlabPenalty.select n hl
        (fun _ h => slope_plateau n h) (abs_slope n)
      have e : target u v p q y x - base p q x = (y.1 x.1,x.1*y.1 x.1+y.2 x.1) := by
        simp only [target,ite_eq_left hs,atSlope,base]
        ext <;> dsimp <;> ring
      have bound : ‖r‖ ≤ amount C M δ n k * δ := by
        unfold r amount
        rw [e,div_mul_cancel₀ _ hd.ne']
        exact H _ _ mf hf M hm hi hw n k x hs hk he
      rcases eq_or_ne r 0 with heq|hne
      · exact .inl heq
      have hpos := pos_of_mul_pos_left ((norm_pos_iff.mpr hne).trans_le bound) hd.le
      refine .inr ⟨k,⟨hs,hk⟩,hpos,?_⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
      exact bound
    · left
      simp [r,LogError.lift,coef,chi_outside n _ hl,slope_outside n _ hl]
  · left
    simp [r,target,hs,LogError.lift,ZeroPrimitive.centered,ZeroPrimitive.outside huv mf hf hs]

end
end DiamondDimerizationEntropy.LogTarget
