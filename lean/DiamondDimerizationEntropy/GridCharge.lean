module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridCharge.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridDiscrepancy
public import DiamondDimerizationEntropy.GridPerimeter
public import DiamondDimerizationEntropy.FlowScope

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section

def chosen (D : Finset Cell) (l r : Cell) (m : ℕ) (S : Finset (Vertex D)) :=
  (pad l r m).filter (fun x => x ∉ box l r ∧ site D x false ∈ S)

private theorem between_iff {V E : Type} [Fintype E] [DecidableEq V]
    (f : E → V) (I O : Finset V) (e : E) :
    e ∈ between f I O ↔ f e ∉ I ∧ f e ∈ O := by simp [between]

theorem charge_sum (σ : Stack) (D : Finset Cell) {l r : Cell} {m : ℕ}
    (sub : pad l r m ⊆ D) (S : Finset (Vertex D)) (q : Wire → ℝ) (i : Tag) (u w : Cell) :
    (∑ e : Bond σ D, if tail σ D e ∈ S ∧
        e ∈ between (tail σ D) (block D l r 0) (block D l r m) then
      restrictFlow σ D q e * (if tag σ D e = i ∧ e.val.1 ∈ box u w then (1:ℝ) else 0) else 0) =
      ∑ x ∈ chosen D l r m S ∩ box u w, if σ x.2.2 = i.1 then q (x,i.2) else 0 := by
  have sm : pad l r 0 ⊆ D := (pad_mono l r (Nat.zero_le _)).trans sub
  have sel (e : Bond σ D) :
      (tail σ D e ∈ S ∧ e ∈ between (tail σ D) (block D l r 0) (block D l r m)) ↔
      e.val.1 ∈ chosen D l r m S := by
    rw [between_iff, tail_block σ D l r 0 sm, tail_block σ D l r m sub, pad_zero,
      chosen, mem_filter, tail]
    tauto
  rcases i with ⟨s,j⟩
  simp only [sel, mul_ite, mul_one, mul_zero, ← sum_filter, tag, Prod.mk.injEq]
  apply sum_bij (fun e _ => e.val.1)
  · intro e he
    obtain ⟨ha,⟨hs,_⟩,hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp ha).2,hb⟩,hs⟩
  · intro e he f hf eq
    exact Subtype.ext (Prod.ext eq ((mem_filter.mp he).2.1.2.trans (mem_filter.mp hf).2.1.2.symm))
  · intro x hx
    obtain ⟨ha,hs⟩ := mem_filter.mp hx
    obtain ⟨hc,hb⟩ := mem_inter.mp ha
    let e := fromCell σ D ⟨x,sub (mem_filter.mp hc).1⟩ j
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,⟨hs,rfl⟩,hb⟩,rfl⟩
  · intro e he
    exact congrArg q (Prod.ext rfl (mem_filter.mp he).2.1.2)

end
end DiamondDimerizationEntropy.GridIce
