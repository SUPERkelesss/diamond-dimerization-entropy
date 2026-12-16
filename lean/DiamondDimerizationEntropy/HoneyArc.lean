module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyArc.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyRiemann

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Real
noncomputable section

def amp (a b t : ℝ) := ‖(a:ℂ)+b*Complex.exp (2*(π:ℂ)*Complex.I*t)‖

theorem amp_nonneg (a b t : ℝ) : 0 ≤ amp a b t := norm_nonneg _

theorem amp_continuous (a b : ℝ) : Continuous (amp a b) := by
  unfold amp
  fun_prop

theorem amp_sq (a b t : ℝ) :
    amp a b t ^ 2 = a^2+b^2+2*a*b*Real.cos (2*π*t) := by
  have e : 2*(π:ℂ)*Complex.I*t = ((2*π*t : ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [amp, e, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination b^2 * Real.sin_sq_add_cos_sq (2*π*t)

theorem amp_flip (a b t : ℝ) : amp a b (1-t) = amp a b t := by
  apply (sq_eq_sq₀ (amp_nonneg _ _ _) (amp_nonneg _ _ _)).mp
  rw [amp_sq,amp_sq,mul_sub,mul_one,Real.cos_two_pi_sub]

theorem amp_anti {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    StrictAntiOn (amp a b) (Set.Icc 0 (1/2)) := by
  have p : 0 < 2*π := by positivity
  have angle {t : ℝ} (h : t ∈ Set.Icc 0 (1/2)) : 2*π*t ∈ Set.Icc 0 π :=
    ⟨mul_nonneg p.le h.1, by linarith [mul_le_mul_of_nonneg_left h.2 p.le]⟩
  intro x hx y hy lt
  by_contra! h
  have s := pow_le_pow_left₀ (show 0 ≤ amp a b x from norm_nonneg _) h 2
  rw [amp_sq,amp_sq] at s
  exact (not_lt_of_ge s) (add_lt_add_right
    (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos (angle hx) (angle hy)
      (mul_lt_mul_of_pos_left lt p)) (by positivity)) _)

theorem amp_sin {x y z : ℝ} (hs : x+y+z=1) (hz : z ∈ Set.Ioo 0 1) :
    amp (Real.sin (π*x)) (Real.sin (π*y)) ((1-z)/2) = Real.sin (π*z) := by
  have pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hz.1)
    (mul_lt_of_lt_one_right pi_pos hz.2)
  apply (sq_eq_sq₀ (amp_nonneg _ _ _) pos.le).mp
  have e : 2*π*((1-z)/2) = π*x+π*y := by linear_combination -π*hs
  have g : π*z = π-(π*x+π*y) := by linear_combination π*hs
  rw [amp_sq,e,g,Real.sin_pi_sub,Real.sin_add,Real.cos_add]
  linear_combination
    -Real.sin (π*x)^2 * Real.sin_sq_add_cos_sq (π*y) -
    Real.sin (π*y)^2 * Real.sin_sq_add_cos_sq (π*x)

end
end DiamondDimerizationEntropy.Honey
