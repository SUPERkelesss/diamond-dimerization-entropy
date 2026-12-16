module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetDiagonal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetCompound

public section
namespace DiamondDimerizationEntropy.Minors
open Finset
variable {ι : Type} [LinearOrder ι]

theorem compound_diag (k : ℕ) (u : ι → ℂ) :
    compound k (Matrix.diagonal u) =
      Matrix.diagonal (fun s : Pick ι k => ∏ i ∈ s.val, u i) := by
  have mem (s : Pick ι k) (i : Fin k) : enum s i ∈ s.val := by
    change enum s i ∈ (↑s.val : Set ι)
    rw [← enum_range]
    exact Set.mem_range_self i
  ext s t
  simp only [compound,Matrix.of_apply]
  by_cases he : s = t
  · subst t
    have eq : (Matrix.diagonal u).submatrix (enum s) (enum s) =
        Matrix.diagonal (fun i => u (enum s i)) := by
      ext i j
      simp [Matrix.diagonal_apply,(enum s).injective.eq_iff]
    rw [eq,Matrix.det_diagonal,Matrix.diagonal_apply_eq]
    refine prod_bij (fun i _ => enum s i) (fun i _ => mem s i)
      (fun _ _ _ _ h => (enum s).injective h) ?_ (fun _ _ => rfl)
    intro y hy
    change y ∈ (↑s.val : Set ι) at hy
    rw [← enum_range] at hy
    obtain ⟨i,rfl⟩ := hy
    exact ⟨i,mem_univ _,rfl⟩
  · have outside : ∃ j, enum t j ∉ s.val := by
      by_contra! h
      apply he
      apply Subtype.ext
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [s.property,t.property])
      intro y hy
      change y ∈ (↑t.val : Set ι) at hy
      rw [← enum_range] at hy
      obtain ⟨j,rfl⟩ := hy
      exact h j
    obtain ⟨j,hj⟩ := outside
    rw [Matrix.diagonal_apply_ne _ he,Matrix.det_apply']
    refine sum_eq_zero fun σ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)
    exact Matrix.diagonal_apply_ne _ (fun h => hj (h ▸ mem s (σ j)))

theorem compound_one (k : ℕ) : compound k (1 : Matrix ι ι ℂ) = 1 := by
  rw [← Matrix.diagonal_one,compound_diag]
  simp

theorem compound_star (k : ℕ) (A : Matrix ι ι ℂ) :
    compound k A.conjTranspose = (compound k A).conjTranspose := by
  ext s t
  exact Matrix.det_conjTranspose (A.submatrix (enum t) (enum s))

end DiamondDimerizationEntropy.Minors
