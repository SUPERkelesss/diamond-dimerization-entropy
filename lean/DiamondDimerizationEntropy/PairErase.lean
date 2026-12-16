module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairErase.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairLevel
public import DiamondDimerizationEntropy.GridErase
import Mathlib.Tactic.NormNum

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

theorem erased (D : Finset Cell) (l r : Cell) (m : ℕ) (q : Double)
    (b : Balanced diamond D q) (h : CanErase D l r m (load q)) (sub : pad l r m ⊆ D) :
    ∃ w : Double, Balanced diamond D w ∧
      (∀ e : Wire, e.1 ∈ box l r → w e ≠ 1) ∧
      (∀ e : Wire, e.1 ∉ pad l r m → w e = q e) := by
  obtain ⟨Z,law,bounds,even,out,int⟩ := h
  have values (e : Wire) : ∃ i : Fin 3, Z e = (i.val : ℝ) := by
    by_cases he : e ∈ edges diamond D
    · obtain ⟨z,hz⟩ := int e he
      obtain ⟨lo,hi⟩ := bounds e he
      rw [hz] at lo hi ⊢
      have hn : 0 ≤ z := by exact_mod_cast lo
      have ht : z ≤ 2 := by exact_mod_cast hi
      refine ⟨⟨z.toNat,by omega⟩,?_⟩
      change (z : ℝ) = (z.toNat : ℝ)
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
    · exact ⟨q e,out e fun hp => he ((mem_edges _ _ _).mpr (.inl (sub hp)))⟩
  choose w hw using values
  have eq : load w = Z := funext fun e => (hw e).symm
  have outside (e : Wire) (he : e.1 ∉ pad l r m) : w e = q e := by
    have same : ((w e).val : ℝ) = (q e).val := (hw e).symm.trans (out e he)
    exact Fin.ext (by exact_mod_cast same)
  refine ⟨w,(balanced_iff _ _ _).mpr ⟨eq.symm ▸ law,?_⟩,?_,outside⟩
  · intro e he
    exact (outside e (fun hp => he ((mem_edges _ _ _).mpr (.inl (sub hp))))).trans (b.2 e he)
  · intro e he one
    have ho := even e he
    rw [hw e,one] at ho
    norm_num at ho

end DiamondDimerizationEntropy.PairGraph
