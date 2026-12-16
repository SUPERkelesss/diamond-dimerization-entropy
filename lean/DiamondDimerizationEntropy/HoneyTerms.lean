module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyTerms.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyPerm

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Minors Finset
noncomputable section
variable {n k : ℕ} [NeZero n] (S T : Pick (Fin n) k)

omit [NeZero n] in
theorem weight_enum (a b : ℝ) (X : Choices n) :
    weight a b S.val X = ∏ i, (if X (enum S i) then b else a) := by
  unfold weight
  rw [← prod_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  symm
  apply prod_bij (fun i _ => enum S i)
  · intro i _; exact enum_mem S _
  · intro i _ j _ h; exact (enum S).injective h
  · intro x hx
    rw [← Finset.mem_coe,← enum_range] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,mem_univ _,rfl⟩
  intro i _
  rfl

theorem hits_term (hn : 2 ≤ n) (a b : ℝ) (e : Shift k) :
    (∏ i, step a b (enum S i) (enum T (e i))) =
      if Hits S T e then (weight a b S.val (arrows S T e):ℂ) else 0 := by
  split
  · next g =>
    rw [weight_enum S,Complex.ofReal_prod]
    apply prod_congr rfl
    intro i _
    rcases g i with h|h
    · simp [step,arrows_on S T e i,h,not_loop hn]
    · have y : arrows S T e (enum S i) = true :=
        (arrows_on S T e i).mpr (by rw [h]; exact not_loop hn _)
      simp [step,h,y,(not_loop hn _).symm]
  next h =>
    unfold Hits at h
    push Not at h
    obtain ⟨i,a',b'⟩ := h
    apply prod_eq_zero (mem_univ i)
    simp [step,a'.symm,b'.symm]

theorem det_entries (hn : 2 ≤ n) (a b : ℝ) :
    compound k (step a b) S T = ∑ e : Shift k, (Equiv.Perm.sign e : ℂ) *
      (if Hits S T e then (weight a b S.val (arrows S T e):ℂ) else 0) := by
  change ((step a b).submatrix (enum S) (enum T)).det = _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,hits_term S T hn]
end

end DiamondDimerizationEntropy.Honey
