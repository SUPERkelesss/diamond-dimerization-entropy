module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyWinner.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyArcBound
public import DiamondDimerizationEntropy.HoneyPressure
import Mathlib.Tactic.FinCases

/-! Supporting slopes of the one-circle pressure determine all three
horizontal currents. Conversely the sine weights realize every interior
point of the saturated triangle. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open PairGraph Real Set
noncomputable section
variable {h a b : Tilt}

theorem winner_supports (w : winner h a) :
    Supports (exp (h 0)) (exp (h 1)) (h 2) (a 2) := by
  intro d
  have l := face_bound (Function.update h 2 d) w.1
  have e := w.2
  rw [face_integral,work,Fin.sum_univ_four] at l e
  simp [Function.update] at l
  linarith only [l,e]

private theorem coord_eq (x : winner h a) (y : winner h b) : a 2 = b 2 :=
  (winner_supports x).unique (winner_supports y) (exp_pos _) (exp_pos _)
    (x.1.1.1 _) (y.1.1.1 _)

/-- No triangle assumption is needed for uniqueness, including at a
degenerate triangle or when a single weight dominates the other two. -/
theorem face_unique : FaceUnique := by
  intro h a b x y
  funext i
  by_cases e : i = 3
  · subst i; exact x.1.2.trans y.1.2.symm
  have f : Equiv.swap i 2 (3 : Fin 4) = 3 :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (by decide)
  simpa using coord_eq (swap_winner i 2 f x) (swap_winner i 2 f y)

def OpenFace (a : Tilt) : Prop := a ∈ face ∧ ∀ i, i ≠ 3 → a i ∈ Ioo 0 1

def sineField (a : Tilt) : Tilt := fun i => log (sin (π*a i))

theorem face_sum (ha : a ∈ face) : a 0 + a 1 + a 2 = 1 := by
  have h := ha.1.2
  rw [Fin.sum_univ_four,ha.2] at h
  linarith

theorem sine_pos {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < sin (π*u) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hu.1) (mul_lt_of_lt_one_right pi_pos hu.2)

private theorem sine_coord (ha : OpenFace a) (w : winner (sineField a) b) : b 2 = a 2 := by
  apply (winner_supports w).at_crossing (exp_pos _) (exp_pos _) (w.1.1.1 _) (ha.1.1.1 _)
  unfold sineField
  rw [exp_log (sine_pos (ha.2 0 (by decide))), exp_log (sine_pos (ha.2 1 (by decide))),
    exp_log (sine_pos (ha.2 2 (by decide)))]
  exact amp_sin (face_sum ha.1) (ha.2 2 (by decide))

theorem sine_winner (ha : OpenFace a) : winner (sineField a) a := by
  obtain ⟨b,w⟩ := winner_exists (sineField a)
  suffices b = a by rwa [this] at w
  funext i
  by_cases e : i = 3
  · subst i; exact w.1.2.trans ha.1.2.symm
  let p := Equiv.swap i (2 : Fin 4)
  have f : p 3 = 3 := Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (by decide)
  have u : OpenFace (a ∘ p) := by
    refine ⟨⟨permute_mem _ ha.1.1,by rw [Function.comp_apply,f,ha.1.2]⟩,?_⟩
    intro j ne
    exact ha.2 _ (fun eq => ne (p.injective (eq.trans f.symm)))
  simpa [p] using sine_coord u (swap_winner i 2 f w)

end
end DiamondDimerizationEntropy.Honey
