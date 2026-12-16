module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneycombStationary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneycombSign
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Stationarity on the honeycomb triangle at fixed y-z. The primitive
is normalized by f(t) = Λ(πt)/π. Only its pointwise derivatives enter. -/

@[expose] public section
namespace DiamondDimerizationEntropy.HoneycombStationary
open Real Set
noncomputable section

variable {f : ℝ → ℝ} {x y z : ℝ}

def Slope (f : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt f (-log (2 * sin (π*t))) t

def variation (f : ℝ → ℝ) (x y z u : ℝ) : ℝ :=
  f (x+2*u) + f (y-u) + f (z-u)

private theorem factor_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < 2 * sin (π*t) :=
  mul_pos two_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos))

theorem sine_relation (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (dx : Slope f x) (dy : Slope f y) (dz : Slope f z)
    (hm : IsLocalMax (variation f x y z) 0) :
    sin (π*x)^2 = sin (π*y) * sin (π*z) := by
  unfold Slope at dx dy dz
  have hi := hasDerivAt_id' (0 : ℝ)
  have ax := dx.comp_of_eq 0 ((hi.const_mul 2).const_add x) (by simp)
  have ay := dy.comp_of_eq 0 (hi.const_sub y) (by simp)
  have az := dz.comp_of_eq 0 (hi.const_sub z) (by simp)
  have he := hm.hasDerivAt_eq_zero ((ax.add ay).add az)
  have hxy : (2 * sin (π*x))^2 = (2 * sin (π*y)) * (2 * sin (π*z)) := by
    apply log_injOn_pos (mem_Ioi.mpr (pow_pos (factor_pos hx) 2))
      (mem_Ioi.mpr (mul_pos (factor_pos hy) (factor_pos hz)))
    rw [log_pow, log_mul (factor_pos hy).ne' (factor_pos hz).ne']
    push_cast
    linarith
  linarith

/-- At |y-z| = 1 no optimality or differentiability input is used. -/
theorem transverse_pos (hs : x+y+z = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hj : y-z ≠ 0) (df : ∀ t ∈ Ioo (0 : ℝ) 1, Slope f t)
    (h : |y-z| < 1 → 0 < x ∧ 0 < y ∧ 0 < z ∧ IsLocalMax (variation f x y z) 0) :
    0 < (y+z-2*x)/3 := by
  apply HoneycombSign.transverse_pos hs hx hy hz hj
  intro hi
  obtain ⟨px,py,pz,hm⟩ := h hi
  have ix : x ∈ Ioo (0 : ℝ) 1 := ⟨px, by linarith⟩
  have iy : y ∈ Ioo (0 : ℝ) 1 := ⟨py, by linarith⟩
  have iz : z ∈ Ioo (0 : ℝ) 1 := ⟨pz, by linarith⟩
  exact sine_relation ix iy iz (df x ix) (df y iy) (df z iz) hm

end
end DiamondDimerizationEntropy.HoneycombStationary
