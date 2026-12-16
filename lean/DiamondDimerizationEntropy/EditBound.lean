module

/- Adapted from ice-residual-entropy/lean/IceEntropy/EditBound.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.EditJensen
public import DiamondDimerizationEntropy.EditTransfer
public import DiamondDimerizationEntropy.EditProduct
public import DiamondDimerizationEntropy.EditScore
public import DiamondDimerizationEntropy.GridColor

@[expose] public section
namespace DiamondDimerizationEntropy.LocalEdit
open Finset Grid3
noncomputable section
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
  (p w : Ω → ℝ) (E A : Cell → Ω → Prop)
  [∀ i, DecidablePred (E i)] [∀ i, DecidablePred (A i)]

def freq (P : Ω → Prop) [DecidablePred P] := ∑ x, if P x then p x else 0

/-- A deterministic replacement may be many-to-one. It suffices to
reconstruct the input using one auxiliary symbol from the alphabet Λ. -/
structure Switch (Λ : Type) (S : Finset Cell) (r : ℕ) (c : ℝ) (i : Cell) where
  run : {x // E i x} → Ω × Λ
  inj : Function.Injective run
  target : ∀ x, A i (run x).1
  tilt : ∀ x, w x.val ≤ c * w (run x).1
  far : ∀ j ∈ S, Disjoint (cube i r) (cube j r) → ∀ x,
    (E j x.val ↔ E j (run x).1) ∧ (A j x.val ↔ A j (run x).1)

theorem bound [Nonempty Λ] {S : Finset Cell} {r : ℕ} {c a : ℝ}
    (hp : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < ∑ x, w x)
    (dominates : ∀ x, p x * (∑ y, w y) ≤ Real.exp a * w x)
    (hc : 0 < c) (sw : ∀ i ∈ S, Nonempty (Switch w E A Λ S r c i)) :
    Real.log (1+(2*(c*Fintype.card Λ))⁻¹) * (∑ i ∈ S, freq p (E i)) -
      Real.log 2 * (∑ i ∈ S, freq p (A i)) ≤ (2*(r:ℝ)+1)^3*a := by
  let C : ℝ := c*Fintype.card Λ
  have cp : 0 < C := mul_pos hc (Nat.cast_pos.mpr Fintype.card_pos)
  let g := fun (i : Cell) (x : Ω) => score C (E i x) (A i x)
  have eq (i : Cell) : ∑ x, p x * g i x =
      Real.log (1+(2*C)⁻¹)*freq p (E i) - Real.log 2*freq p (A i) := by
    simp only [freq,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases he : E i x <;> by_cases ha : A i x <;>
      simp [g,score,he,ha] <;> ring
  simp only [mul_sum,← sum_sub_distrib]
  change (∑ i ∈ S, (Real.log (1+(2*C)⁻¹)*freq p (E i) - Real.log 2*freq p (A i))) ≤ _
  simp_rw [← eq]
  refine hue_sum r S _ fun T sub disj => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply tilted p w _ hp sum _ dominates pos
  apply exponential w g T hw
  intro i hi f hf inv
  apply score_test _ (E i) (A i) cp (fun x => mul_nonneg (hw x) (hf x))
  obtain ⟨s⟩ := sw i (sub hi)
  refine transfer w f _ _ s.run s.inj s.target ?_ hw hf hc.le s.tilt
  intro x
  apply inv
  intro j hj ne
  obtain ⟨u,v⟩ := s.far j (sub hj) (disj i hi j hj ne.symm) x
  simp only [g,score,u,v]

end

end DiamondDimerizationEntropy.LocalEdit
