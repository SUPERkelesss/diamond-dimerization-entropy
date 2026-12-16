module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalPaste.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalFits

/-! Exact admissibility and pointwise cost of a localized trial,
including the top seam, the base and all saturated constraints. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T t : ℕ} {U : Flow (ZMod M)} {V : Flow (ZMod N)} {χ : ZMod M → ℝ}
  {σ : ℕ → Bool} {B δ ε r : ℝ}
variable {α β : ℝ}

structure Patch (σ : ℕ → Bool) (T t : ℕ) (B α β ε : ℝ) (U : Flow (ZMod M))
    (V : Flow (ZMod N)) (χ : ZMod M → ℝ) : Prop where
  slow : Sealed 0 1 1 σ T U
  trial : Free 1 0 1 σ t V
  top : ∀ x, V.b t x = B
  height : t ≤ T
  first : Slack U σ T α
  second : Slack V σ t β
  a : 0 ≤ α
  b : 0 ≤ β
  small : 0 < ε
  le : ε ≤ 1
  fits : Fits χ U t B α β ε

def used (χ : ZMod M → ℝ) (y : ZMod M) : ℝ := if χ y = 0 then 0 else 1

def fee (χ : ZMod M → ℝ) (ε : ℝ) (y : ZMod M) :=
  (used χ y + used χ (y-1))*(ε*bulkP 0)

def overhead [NeZero M] (χ : ZMod M → ℝ) (ε : ℝ) := 𝔼 y, fee χ ε y

namespace Patch
variable (a : Patch σ T t B α β ε U V χ)
include a

theorem row {k : ℕ} (hk : k < t) (p : Rect N M) :
    (insertFlow U V χ t B).row σ k p ∈ domain ∧
    charge ((insertFlow U V χ t B).row σ k p) ≤
      (1-χ p.2)*charge (U.row σ k p.2) + χ p.2*charge (V.row σ k p.1) + ε*bulkP 0 := by
  have h := a.fits.pos p.2
  have h' := a.fits.le p.2
  have m : 0 ≤ (1-χ p.2)*α + χ p.2*β :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr h') a.a) (mul_nonneg h a.b)
  have g := mix_slack (a.first.row k (hk.trans_le a.height) p.2) (a.second.row k hk p.1) h h'
  have y := charge_mix (a.slow.ok k (hk.trans_le a.height) p.2) (a.trial.ok k hk p.1) h h'
  simp only [Flow.row,← marks_mix] at g y
  have e := adjust g m a.small a.le (a.fits.error a.slow.ok a.trial.ok a.height (k+1) p)
  rw [Flow.row,insert_b hk]
  simp only [insertFlow,ite_eq_left hk]
  exact ⟨e.1,e.2.trans (add_le_add_left y _)⟩

theorem fee_bound {k : ℕ} (hk : k < t) (p : Rect N M) :
    charge ((insertFlow U V χ t B).row σ k p) ≤
      (1-χ p.2)*charge (U.row σ k p.2) + χ p.2*charge (V.row σ k p.1) + fee χ ε p.2 := by
  by_cases h : χ p.2 = 0 ∧ χ (p.2-1) = 0
  · simp [fee,used,h.1,h.2,Flow.row,insertFlow,hk,correct,diff]
  refine (a.row hk p).2.trans (add_le_add_right ?_ _)
  apply le_mul_of_one_le_left (mul_nonneg a.small.le bulk_nonneg)
  unfold used
  split_ifs <;> norm_num
  tauto

theorem valid : Sealed (east N M) (north N M) 1 σ T (insertFlow U V χ t B) := by
  refine ⟨⟨insert_div a.slow.div a.trial.div a.top χ,?_,
    a.fits.base a.slow.ok a.trial.ok a.height a.first a.second a.a a.b a.le⟩,?_⟩
  · intro k hk p
    rcases lt_or_ge k t with l|l
    · exact (a.row l p).1
    rw [insert_tail l]
    exact a.slow.ok k hk _
  exact fun p => (insert_top a.top a.height U χ p).trans (a.slow.top p.2)

end Patch

end
end DiamondDimerizationEntropy.Localize
