module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyEmbedLaw.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyEmbed

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
variable {n : ℕ} [NeZero n]

private theorem wrap (m : ℕ) : (0 - 1 : Fin (m+1)) = Fin.last m := by
  rw [sub_eq_iff_eq_add, Fin.last_add_one]

private theorem pred_middle (w : Move n) (i : Fin n) :
    embed w (middle n i - 1) = before w i := by
  unfold before
  split
  next h =>
    rw [show middle n i - 1 = 0 by
      ext
      rw [Fin.val_sub_one_of_ne_zero (middle_ne_zero i),middle_val,h]
      simp, embed_zero]
  next h =>
    rw [show middle n i - 1 = middle n (i-1) by
      ext
      rw [Fin.val_sub_one_of_ne_zero (middle_ne_zero i),middle_val,middle_val,
        Fin.val_sub_one_of_ne_zero h]
      have := Fin.val_zero (n := n)
      omega, embed_middle]

theorem embed_legal (S T : Mask n) (w : Move n) (h : legal S T w) :
    cyclic (left S w.1) (right T (w.2 (0-1))) (embed w) := by
  have cases' (i : Fin (n+2)) : i = 0 ∨ (∃ j, i = middle n j) ∨ i = Fin.last (n+1) := by
    by_cases hi : i = 0
    · exact Or.inl hi
    by_cases hl : i = Fin.last (n+1)
    · exact Or.inr (Or.inr hl)
    have hz : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have ht : i.val ≠ n+1 := fun e => hl (Fin.ext e)
    exact Or.inr (Or.inl ⟨⟨i.val-1, by omega⟩, by ext; rw [middle_val]; simp; omega⟩)
  constructor
  · intro i
    rcases cases' i with rfl | ⟨j,rfl⟩ | rfl
    · simp
    · simpa using h.1 j
    · simp
  intro i
  rcases cases' i with rfl | ⟨j,rfl⟩ | rfl
  · rw [wrap (n+1)]
    simp [pick,amount]
  · simpa [pick,pred_middle] using h.2 j
  · have hl : Fin.last (n+1) - 1 = middle n (0-1) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      ext
      rw [Fin.val_sub_one_of_ne_zero (by simp),middle_val,wrap]
      simp
    simp [hl,pick,amount]

end DiamondDimerizationEntropy.Honey
