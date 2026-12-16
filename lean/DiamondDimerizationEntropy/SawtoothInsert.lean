module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SawtoothInsert.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SawtoothData


@[expose] public section
namespace DiamondDimerizationEntropy.SawtoothOrder
open Set
noncomputable section

def plane (τ x _z : ℝ) := x/4-τ/48

private theorem inc (τ x y : ℝ) (h : x ≤ y) :
    let g := fun u => min (min (u/2) 0) (plane τ u 0)
    0 ≤ g y - g x ∧ g y - g x ≤ (y-x)/2 := by
  dsimp only [plane]
  constructor
  · exact sub_nonneg.mpr (min_le_min (min_le_min (by linarith) le_rfl) (by linarith))
  · rw [sub_le_iff_le_add, add_min, add_min]
    exact le_min (le_min ((min_le_of_left_le (min_le_of_left_le (by linarith))))
      (min_le_of_left_le (min_le_of_right_le (by linarith)))) (min_le_of_right_le (by linarith))

theorem exists_insert {B τ : ℝ} (hB : 0 < B) (hC : B < 1/2) (ht : 0 < τ)
    (hu : 4*τ < min B (1/2-B)) :
    ∃ f : ℝ → ℝ, (∀ x, f (x+1) = f x+B) ∧ f ≤ bottom B ∧
      (∀ x y, x ≤ y → 0 ≤ f y-f x ∧ f y-f x ≤ (y-x)/2) ∧
      ∀ x ∈ Icc (-2*B) (1-2*B), f x = min (min (x/2) 0) (plane τ x 0) := by
  obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu
  let g := fun u => min (min (u/2) 0) (plane τ u 0)
  have gl : g (-2*B) = -B := by
    unfold g plane
    rw [min_eq_left (by linarith : -2*B/2 ≤ 0), min_eq_left (by linarith)]
    ring
  have gr : g (1-2*B) = 0 := by
    unfold g plane
    rw [min_eq_right (by linarith : 0 ≤ (1-2*B)/2), min_eq_left (by linarith)]
  let k := fun x : ℝ => ⌊x+2*B⌋
  let t := fun x : ℝ => x - k x
  have lo (x : ℝ) : -2*B ≤ t x := by unfold t k; linarith [Int.floor_le (x+2*B)]
  have hi (x : ℝ) : t x ≤ 1-2*B := by unfold t k; linarith [Int.lt_floor_add_one (x+2*B)]
  let f := fun x => g (t x) + B*k x
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x
    have e : k (x+1) = k x + 1 := by
      unfold k
      rw [show x+1+2*B = x+2*B+1 by ring, Int.floor_add_one]
    have et : t (x+1) = t x := by unfold t; rw [e, Int.cast_add, Int.cast_one]; ring
    unfold f
    rw [et, e, Int.cast_add, Int.cast_one]
    ring
  · intro x
    have e := bottom_add_int hB hC (t x) (k x)
    rw [show t x + k x = x by unfold t; ring, bottom_formula hB hC ⟨lo x, hi x⟩] at e
    rw [e]
    exact add_le_add_left (min_le_left _ _) _
  · intro x y hxy
    have h : k x ≤ k y := Int.floor_mono (by linarith : x+2*B ≤ y+2*B)
    rcases h.eq_or_lt with he | he
    · have h' : t x ≤ t y := by unfold t; rw [he]; linarith
      have eq : t y - t x = y-x := by unfold t; rw [he]; ring
      have p : 0 ≤ g (t y) - g (t x) ∧ g (t y) - g (t x) ≤ (t y - t x)/2 :=
        inc τ _ _ h'
      rw [eq] at p
      unfold f
      rw [he, add_sub_add_right_eq_sub]
      exact p
    · have gap : 0 ≤ (k y : ℝ) - k x - 1 := by
        have : (k x : ℝ) + 1 ≤ k y := by exact_mod_cast (show k x + 1 ≤ k y by omega)
        linarith
      have p : 0 ≤ g (1-2*B) - g (t x) ∧ g (1-2*B) - g (t x) ≤ (1-2*B-t x)/2 :=
        inc τ _ _ (hi x)
      have q : 0 ≤ g (t y) - g (-2*B) ∧ g (t y) - g (-2*B) ≤ (t y - -2*B)/2 :=
        inc τ _ _ (lo y)
      rw [gr] at p
      rw [gl] at q
      unfold f
      unfold t at p q ⊢
      constructor
      · linarith [mul_nonneg hB.le gap]
      · linarith [mul_nonneg (sub_nonneg.mpr hC.le) gap]
  · intro x hx
    change g (t x) + B*k x = g x
    rcases hx.2.eq_or_lt with e | e
    · subst x
      have h : k (1-2*B) = 1 := by unfold k; rw [sub_add_cancel]; simp
      unfold t
      rw [h, Int.cast_one, show 1-2*B-1 = -2*B by ring, gl, gr]
      ring
    · have h : k x = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1],by linarith⟩
      simp [t,h]

end
end DiamondDimerizationEntropy.SawtoothOrder
