module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridAlgebra.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridUpper

/-! Linear identities for finite-volume totals and cell averages. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {N m t l : ℕ} [NeZero N] [NeZero l] {f g : ℕ → ℕ → ℝ}

theorem total_zmod (N t : ℕ) [NeZero N] (f : ℕ → ZMod N → ℝ) :
    total N t (fun i k => f k i) = (∑ k ∈ range t, 𝔼 x, f k x)/N := by
  simp only [total,Slow.zavg N]

theorem total_add (N t : ℕ) (f g : ℕ → ℕ → ℝ) :
    total N t (fun i k => f i k+g i k) = total N t f + total N t g := by
  simp only [total,expect_add_distrib,sum_add_distrib,add_div]

theorem total_sub (N t : ℕ) (f g : ℕ → ℕ → ℝ) :
    total N t (fun i k => f i k-g i k) = total N t f - total N t g := by
  simp only [total,expect_sub_distrib,sum_sub_distrib,sub_div]

theorem total_mul (N t : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    total N t (fun i k => c*f i k) = c*total N t f := by
  simp only [total,← mul_expect,← mul_sum,mul_div_assoc]

theorem total_const (N : ℕ) [NeZero N] (t : ℕ) (c : ℝ) :
    total N t (fun _ _ => c) = coord N t * c := by
  simp only [total,expect_const (nonempty_range_iff.mpr (NeZero.ne N)),sum_const,card_range,
    nsmul_eq_mul,coord]
  ring

theorem total_nonneg (p : ∀ i < N, ∀ k < t, 0 ≤ f i k) :
    0 ≤ total N t f := by
  have z := total_mono (K := N) (f := fun _ _ => 0) p
  simpa only [total_const,mul_zero] using z

omit [NeZero N] in
theorem total_cut (l : m ≤ t) (p : ∀ i < N, ∀ k < t, f i k ≤ g i k) :
    total N m g-total N m f ≤ total N t g-total N t f := by
  rw [← total_sub,← total_sub]
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (range_mono l) ?_)
    (Nat.cast_nonneg _)
  exact fun _ hk _ => expect_nonneg fun _ hi =>
    sub_nonneg.mpr (p _ (mem_range.mp hi) _ (mem_range.mp hk))

theorem coarse_sub (l : ℕ) (f g : ℕ → ℕ → ℝ) (i k : ℕ) :
    coarse l (fun x z => f x z-g x z) i k = coarse l f i k-coarse l g i k := by
  simp only [coarse,expect_sub_distrib]

theorem coarse_mul (l : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) (i k : ℕ) :
    coarse l (fun x z => c*f x z) i k = c * coarse l f i k := by
  simp only [coarse,← mul_expect]

theorem coarse_const (l : ℕ) [NeZero l] (c : ℝ) (i k : ℕ) :
    coarse l (fun _ _ => c) i k = c := by
  simp only [coarse,expect_const (nonempty_range_iff.mpr (NeZero.ne l))]

end
end DiamondDimerizationEntropy.ScalarGrid
