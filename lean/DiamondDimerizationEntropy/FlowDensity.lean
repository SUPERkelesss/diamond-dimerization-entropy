module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowDensity.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowBoundary
public import DiamondDimerizationEntropy.GrowthThree
import Mathlib.Tactic.Ring

/-! A finite three-dimensional estimate for the boundary of a minimum cut.
The box sizes are unrestricted and constants are independent of the flows. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

structure Sample (Q : ℕ → Finset V) (A : Finset E) (k n : ℕ) : Prop where
  nesting : Monotone Q
  neighbors : ∀ j < n, ∀ e, (l e ∈ Q j → r e ∈ Q (j+1)) ∧ (r e ∈ Q j → l e ∈ Q (j+1))
  inside : touch l r (Q n) ⊆ A
  degree : ∀ D ⊆ Q n, (touch l r D).card ≤ k*D.card
  iso : ∀ D ⊆ Q n, D.card^2 ≤ (k*(border l r D).card)^3
  lines : ∀ S : Finset V, (S ∩ Q n).card * (Sᶜ ∩ Q n).card ≤
      k * (n+1)^4 * (border l r S ∩ A).card

def loss (k : ℕ) := (7*(k*k*k))^3

variable {Q : ℕ → Finset V} {A : Finset E} {k n : ℕ} {b : V → ℝ}
  {lo hi h : E → ℝ} {δ : ℝ} {S : Finset V}

omit [Fintype V] [DecidableEq E] in
theorem touch_mono {A B : Finset V} (h : A ⊆ B) : touch l r A ⊆ touch l r B := by
  intro e he
  exact (mem_touch l r).mpr (((mem_touch l r).mp he).imp (@h _) (@h _))

theorem Sample.density (sample : Sample l r Q A k n) (hk : 1 ≤ k) (hd : div l r h = b)
    (hp : 0 < δ) (good : ∀ e ∈ A, margin lo hi h δ k e)
    (m : Minimum l r b lo hi S) (seed : (S ∩ Q 0).Nonempty) :
    (n+1)^3 ≤ loss k * (S ∩ Q n).card := by
  apply GrowthThree.density (fun j => (S ∩ Q j).card) (k*k*k) n
    (by have : 0 < k := hk; exact Nat.succ_le_of_lt (by positivity)) (card_pos.mpr seed)
  intro j hj
  let B := S ∩ Q j
  let D := (S ∩ Q (j+1)) \ B
  have sub : B ⊆ Q n := inter_subset_right.trans (sample.nesting hj.le)
  have ds : D ⊆ Q n :=
    sdiff_subset.trans (inter_subset_right.trans (sample.nesting hj))
  have next : ∀ e ∈ border l r B, l e ∈ S → r e ∈ S → e ∈ touch l r D := by
    intro e he ls rs
    have edge := sample.neighbors j hj e
    simp only [mem_border,B,mem_inter] at he
    apply (mem_touch l r).mpr
    by_cases lb : l e ∈ Q j
    · exact Or.inr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨rs,edge.1 lb⟩,fun hr =>
        he (iff_of_true ⟨ls,lb⟩ (mem_inter.mp hr))⟩)
    · have rb : r e ∈ Q j := by tauto
      exact Or.inl (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ls,edge.2 rb⟩,fun hl =>
        lb (mem_inter.mp hl).2⟩)
  have bound := m.local l r hd hp (show B ⊆ S from inter_subset_left)
    (fun e he => good e (sample.inside (touch_mono l r sub he))) next
  have ec : D.card = (S ∩ Q (j+1)).card - (S ∩ Q j).card :=
    card_sdiff_of_subset (inter_subset_inter (Subset.refl _) (sample.nesting (Nat.le_succ _)))
  refine (sample.iso B sub).trans (Nat.pow_le_pow_left ?_ 3)
  rw [← ec]
  calc
    _ ≤ k * (k * (k * D.card)) :=
      Nat.mul_le_mul_left k (bound.trans (Nat.mul_le_mul_left k (sample.degree _ ds)))
    _ = _ := by ring

theorem Sample.border_lower (sample : Sample l r Q A k n) (hk : 1 ≤ k)
    (hd : div l r h = b) (hp : 0 < δ) (good : ∀ e ∈ A, margin lo hi h δ k e)
    (m : Minimum l r b lo hi S)
    (seed : (S ∩ Q 0).Nonempty) (other : (Sᶜ ∩ Q 0).Nonempty) :
    (n+1)^2 ≤ loss k ^ 2 * k * (border l r S ∩ A).card := by
  have hs := sample.density l r hk hd hp good m seed
  have hb : ∑ v, b v = 0 := hd ▸ total_div_zero l r h
  have hc := sample.density l r hk ((div_neg l r h).trans (congrArg Neg.neg hd))
    hp (fun e he => (good e he).neg) (m.compl l r hb) other
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (n+1)^4)
  calc
    _ = (n+1)^3 * (n+1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul hs hc
    _ = loss k ^ 2 * ((S ∩ Q n).card * (Sᶜ ∩ Q n).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (loss k ^ 2) (sample.lines S)
    _ = _ := by ring

end

end DiamondDimerizationEntropy.FlowHall
