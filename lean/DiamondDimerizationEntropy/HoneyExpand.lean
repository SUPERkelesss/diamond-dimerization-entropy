module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyExpand.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyCyclic
public import DiamondDimerizationEntropy.HoneyPerm

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Minors Finset

theorem ring_expand {n k : ℕ} [NeZero n] (S T : Pick (Fin n) k) (hn : 2 ≤ n) (a b : ℝ) :
    ringSum a b S.val T.val =
      ∑ e : Shift k, if Hits S T e then weight a b S.val (arrows S T e) else 0 := by
  rw [ringSum, ← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun e _ => arrows S T e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    refine mem_filter.mpr ⟨mem_univ _, (cyclic_iff _ _ _).mpr
      ⟨?_, arrows_bij S T (mem_filter.mp he).2⟩⟩
    intro i hi
    by_contra h
    rw [arrows_off S T e i h] at hi
    contradiction
  · exact fun _ he _ hf => arrows_inj S T (mem_filter.mp he).2 (mem_filter.mp hf).2
  · intro X hX
    obtain ⟨inside,g⟩ := (cyclic_iff _ _ _).mp (mem_filter.mp hX).2
    obtain ⟨e,he,eq⟩ := arrows_surj S T hn X inside g
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,eq⟩

theorem ring_off {n : ℕ} [NeZero n] (S T : Mask n) (h : T.card ≠ S.card) (a b : ℝ) :
    ringSum a b S T = 0 := by
  apply sum_eq_zero
  intro X _
  apply ite_eq_right
  intro hx
  have g := ((cyclic_iff _ _ _).mp hx).2
  have eq : S.image (dest X) = T := by
    apply Finset.coe_injective
    rw [Finset.coe_image, g.image_eq]
  exact h (eq ▸ card_image_of_injOn g.2.1)

end DiamondDimerizationEntropy.Honey
