module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyMinor.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyTerms
public import DiamondDimerizationEntropy.HoneyOrder
public import DiamondDimerizationEntropy.HoneyExpand
import Mathlib.Basic.Complex.BigOperators

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
noncomputable section
variable {n : ℕ}
 [NeZero n]
open Minors

theorem minor_lower (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S T : Mask n) :
    ‖Minors.lift (step a b) S T‖ ≤ row a b S T := by
  by_cases h : T.card = S.card
  · let s : Pick (Fin n) S.card := ⟨S,rfl⟩
    let t : Pick (Fin n) S.card := ⟨T,h⟩
    apply le_trans _ (ring_le ha hb S T)
    change ‖Minors.lift (step a b) s.val t.val‖ ≤ ringSum a b s.val t.val
    rw [lift_eq,det_entries _ _ hn,ring_expand _ _ hn]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro e _
    have sg : ‖(Equiv.Perm.sign e : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> simp [h]
    rw [norm_mul,sg,one_mul]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn ha hb _ _)]
    rw [norm_zero]
  rw [lift_off _ _ _ h,norm_zero]
  exact row_nn ha hb _ _

theorem minor_open (hn : 2 ≤ n) (a b : ℝ) (S T : Mask n)
    (cut : ∀ i ∈ S, i.val+1 < n) :
    Minors.lift (step a b) S T = (ringSum a b S T : ℂ) := by
  by_cases h : T.card = S.card
  · let s : Pick (Fin n) S.card := ⟨S,rfl⟩
    let t : Pick (Fin n) S.card := ⟨T,h⟩
    change Minors.lift (step a b) s.val t.val = (ringSum a b s.val t.val : ℂ)
    rw [lift_eq,det_entries _ _ hn,ring_expand _ _ hn,Complex.ofReal_sum]
    apply sum_congr rfl
    intro e _
    split
    · next g =>
      have := no_wrap s t hn cut e g
      simp [this]
    simp
  rw [lift_off _ _ _ h,ring_off _ _ h,Complex.ofReal_zero]

end

end DiamondDimerizationEntropy.Honey
