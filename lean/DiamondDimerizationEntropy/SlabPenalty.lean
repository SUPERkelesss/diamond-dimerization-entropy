module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlabPenalty.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Only the first and last unit layers carry the boundary penalty.
At the joins choose the outer layer, since the vanishing assumption
holds only on the open inner interval. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SlabPenalty
open Set Finset
noncomputable section

def edge (n : ℕ) (k : Fin (n+2)) : ℝ :=
  if k.val = 0 ∨ k.val = n+1 then 1 else 0

def unitBand {n : ℕ} (k : Fin (n+2)) (l : ℝ) : Prop :=
  (k.val : ℝ) ≤ l ∧ l ≤ (k.val : ℝ)+1

theorem select (n : ℕ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) ((n : ℝ)+2))
    {d : ℝ → ℝ} (vanish : ∀ x ∈ Ioo (1 : ℝ) ((n : ℝ)+1), d x = 0)
    (bound : ∀ x, |d x| ≤ 1) :
    ∃ k : Fin (n+2), unitBand k l ∧ |d l| ≤ edge n k := by
  rcases le_or_gt l 1 with h | h
  · exact ⟨0,by simpa [unitBand] using And.intro hl.1 h,by simpa [edge] using bound l⟩
  rcases le_or_gt ((n : ℝ)+1) l with h' | h'
  · refine ⟨Fin.last (n+1),?_,by simpa [edge] using bound l⟩
    simp only [unitBand,Fin.val_last,Nat.cast_add,Nat.cast_one]
    exact ⟨h',by linarith [hl.2]⟩
  have he : ⌊l⌋₊ < n+2 := by
    apply Nat.floor_lt hl.1 |>.mpr
    push_cast
    linarith
  refine ⟨⟨⌊l⌋₊,he⟩,⟨Nat.floor_le hl.1,(Nat.lt_floor_add_one l).le⟩,?_⟩
  rw [vanish l ⟨h,h'⟩,abs_zero]
  unfold edge
  split <;> norm_num

theorem sum_edge (n : ℕ) : ∑ k, edge n k ≤ 2 := by
  calc
    _ ≤ ∑ k : Fin (n+2), ((if k = 0 then (1 : ℝ) else 0) +
        (if k = Fin.last (n+1) then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro k _
      simp only [edge,Fin.ext_iff,Fin.val_zero,Fin.val_last]
      split_ifs <;> norm_num
      omega
    _ = 2 := by rw [Finset.sum_add_distrib]; norm_num

theorem limit {E C M : ℝ} (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (h : ∀ n : ℕ, 0 ≤ ((n : ℝ)+1)*E + ∑ k : Fin (n+2), C*(M+edge n k)) :
    -C*M ≤ E := by
  by_contra! hn
  have hp : 0 < -(E+C*M) := by linarith
  obtain ⟨n,hbig⟩ := exists_nat_gt ((C*M+2*C) / -(E+C*M))
  rw [div_lt_iff₀ hp] at hbig
  have h₁ := h n
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  push_cast at h₁
  linarith only [h₁,hbig,hp,mul_le_mul_of_nonneg_left (sum_edge n) hC]

end
end DiamondDimerizationEntropy.SlabPenalty
