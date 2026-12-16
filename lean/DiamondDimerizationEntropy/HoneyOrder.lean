module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyOrder.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyPerm

public section
namespace DiamondDimerizationEntropy.Honey
open Minors

private theorem mono_id {k : ℕ} (e : Shift k) (he : StrictMono e) : e = 1 := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
  have le (f : Shift (k+1)) (hf : StrictMono f) (i : Fin (k+1)) : i ≤ f i := by
    induction i using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih =>
      have lt := ih.trans_lt (hf Fin.castSucc_lt_succ)
      exact lt
  have inv : StrictMono e.symm := by
    intro i j hij
    apply he.lt_iff_lt.mp
    simpa using hij
  ext i
  exact le_antisymm (by simpa using le e.symm inv (e i)) (le e he i)

theorem no_wrap {n k : ℕ} [NeZero n] (S T : Pick (Fin n) k) (hn : 2 ≤ n)
    (cut : ∀ i ∈ S.val, i.val + 1 < n) (e : Shift k) (g : Hits S T e) : e = 1 := by
  have bounds (i : Fin k) : (enum S i).val ≤ (enum T (e i)).val ∧
      (enum T (e i)).val ≤ (enum S i).val + 1 := by
    rcases g i with eq|eq
    · rw [eq]
      omega
    · rw [eq,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hn,
        Nat.mod_eq_of_lt (cut _ (enum_mem S i))]
      omega
  apply mono_id e
  intro i j hij
  apply (enum T).lt_iff_lt.mp
  have ne := (enum T).injective.ne (e.injective.ne hij.ne)
  have lt := (enum S).strictMono hij
  have hi := bounds i
  have hj := bounds j
  omega

end DiamondDimerizationEntropy.Honey
