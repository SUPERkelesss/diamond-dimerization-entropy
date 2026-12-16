module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridMixedLines.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBoundary
public import Mathlib.Data.Int.Interval

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

private theorem line {l r : ℤ} (f : ℤ → Bool)
    (adj : ∀ x ∈ Icc l r, x+1 ∈ Icc l r → f x = f (x+1))
    {p q : ℤ} (hp : p ∈ Icc l r) (hq : q ∈ Icc l r) : f p = f q := by
  have base (n : ℕ) (hn : l+n ≤ r) : f l = f (l+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (ih (by omega)).trans (adj _ (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)))
  have all (x : ℤ) (hx : x ∈ Icc l r) : f l = f x := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    have e := base (x-l).toNat (by omega)
    rwa [show l + ((x-l).toNat : ℤ) = x by omega] at e
  exact (all p hp).symm.trans (all q hq)

theorem mixed_lines {l₁ r₁ l₂ r₂ l₃ r₃ : ℤ} (B : Finset Cell) (a : Cell → Bool)
    (adj : ∀ d ∈ ({e1,e2,e3} : Finset Cell),
      ∀ x ∈ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃,
        x+d ∈ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃ →
        x ∉ B → x+d ∉ B → a x = a (x+d))
    {p q : Cell} (hp : p ∈ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃)
    (hq : q ∈ Icc l₁ r₁ ×ˢ Icc l₂ r₂ ×ˢ Icc l₃ r₃) (ne : a p ≠ a q) :
    (∃ x, (x,p.2.1,p.2.2) ∈ B) ∨ (∃ y, (q.1,y,p.2.2) ∈ B) ∨ (∃ z, (q.1,q.2.1,z) ∈ B) := by
  by_contra! bad
  obtain ⟨bx,by',bz⟩ := bad
  simp only [mem_product] at hp hq adj
  apply ne
  calc
    a p = a (q.1,p.2.1,p.2.2) := by
      refine line (fun x => a (x,p.2.1,p.2.2)) ?_ hp.1 hq.1
      intro x hx hx'
      have e := adj e1 (by simp) (x,p.2.1,p.2.2) ⟨hx,hp.2⟩
      simp only [e1,Prod.mk_add_mk,add_zero] at e
      exact e ⟨hx',hp.2⟩ (bx _) (bx _)
    _ = a (q.1,q.2.1,p.2.2) := by
      refine line (fun y => a (q.1,y,p.2.2)) ?_ hp.2.1 hq.2.1
      intro y hy hy'
      have e := adj e2 (by simp) (q.1,y,p.2.2) ⟨hq.1,hy,hp.2.2⟩
      simp only [e2,Prod.mk_add_mk,add_zero] at e
      exact e ⟨hq.1,hy',hp.2.2⟩ (by' _) (by' _)
    _ = a q := by
      refine line (fun z => a (q.1,q.2.1,z)) ?_ hp.2.2 hq.2.2
      intro z hz hz'
      have e := adj e3 (by simp) (q.1,q.2.1,z) ⟨hq.1,hq.2.1,hz⟩
      simp only [e3,Prod.mk_add_mk,add_zero] at e
      exact e ⟨hq.1,hq.2.1,hz'⟩ (bz _) (bz _)

end DiamondDimerizationEntropy.Grid3
