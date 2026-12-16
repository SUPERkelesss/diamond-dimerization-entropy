module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TraceNorm.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SeamPressure
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

/-! The even alternating trace differs from the corresponding power of
the Euclidean operator norm by a factor between one and the dimension. -/

@[expose] public section
namespace DiamondDimerizationEntropy.TraceNorm
open Matrix Unitary
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem psd_lower {A : Matrix n n ℝ} (ha : A.PosSemidef) (k : ℕ) :
    ‖A‖ ^ k ≤ (A ^ k).trace := by
  have hn : ‖A‖ = ‖ha.1.eigenvalues‖ := by
    conv_lhs =>
      rw [ha.1.spectral_theorem, conjStarAlgAut_apply, ← coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    rfl
  have ht : (A ^ k).trace = ∑ i, ha.1.eigenvalues i ^ k := by
    conv_lhs =>
      rw [ha.1.spectral_theorem, ← map_pow, conjStarAlgAut_apply,
        trace_mul_cycle, coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    rfl
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ ha.1.eigenvalues
    Finset.univ_nonempty
  have hl : ‖ha.1.eigenvalues‖ ≤ ha.1.eigenvalues i := by
    apply (pi_norm_le_iff_of_nonneg (ha.eigenvalues_nonneg i)).mpr
    intro j
    rw [Real.norm_of_nonneg (ha.eigenvalues_nonneg j)]
    exact hm j (Finset.mem_univ j)
  rw [hn,ht]
  exact (pow_le_pow_left₀ (norm_nonneg _) hl k).trans
    (Finset.single_le_sum (f := fun j => ha.1.eigenvalues j ^ k)
      (fun j _ => pow_nonneg (ha.eigenvalues_nonneg j) k) hi)

omit [Nonempty n] in
private theorem gram (M : Matrix n n ℝ) : ‖M * Mᵀ‖ = ‖M‖ ^ 2 := by
  simpa [sq, Matrix.star_eq_conjTranspose] using (CStarRing.norm_self_mul_star (x := M))

theorem lower (M : Matrix n n ℝ) (k : ℕ) :
    ‖M‖ ^ (2*k) ≤ ((M * Mᵀ) ^ k).trace := by
  rw [pow_mul, ← gram M]
  apply psd_lower
  simpa using posSemidef_self_mul_conjTranspose M

theorem upper (M : Matrix n n ℝ) (k : ℕ) :
    ((M * Mᵀ) ^ k).trace ≤ (Fintype.card n : ℝ) * ‖M‖ ^ (2*k) := by
  rw [pow_mul, ← gram M]
  exact (SeamPressure.trace_le _).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity))

end
end DiamondDimerizationEntropy.TraceNorm
