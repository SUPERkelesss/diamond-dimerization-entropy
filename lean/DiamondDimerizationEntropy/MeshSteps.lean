module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSteps.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshWeight

/-! Bounds for the oscillation of a horizontal test in the image of
one of the raw diamond tiles, including the signed vertical shear. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism OpenRouting
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {f : G → ℝ} {ε : ℝ}

def Grad (x y : G) (ε : ℝ) (f : G → ℝ) :=
  ∀ p v, v = x ∨ v = y → |f (p+v)-f p| ≤ ε

namespace Grad
variable (h : Grad x y ε f)
include h

theorem nonneg : 0 ≤ ε := (abs_nonneg _).trans (h 0 x (.inl rfl))

theorem back (p v : G) (hv : v = x ∨ v = y) : |f (p-v)-f p| ≤ ε := by
  simpa only [sub_add_cancel,abs_sub_comm (f p)] using h (p-v) v hv

theorem signed (p v : G) (hv : v = x ∨ v = y) (s : Bool) :
    |f (p+orient s v)-f p| ≤ ε := by
  cases s
  · simpa [sub_eq_add_neg] using h.back p v hv
  · exact h p v hv

theorem jump_le (p : G) (s : Bool) (i : Fin 3) :
    |f (p-jump x y s i)-f p| ≤ ε := by
  fin_cases i
  · simpa [jump] using h.signed p y (.inr rfl) s
  · cases s
    · simpa [jump] using h p x (.inl rfl)
    · exact h.back p x (.inl rfl)
  · simpa [jump] using h.signed p x (.inl rfl) s

theorem zstep (p v : G) (hv : v = x ∨ v = y) (n : ℤ) :
    |f (p+n • v)-f p| ≤ |(n:ℝ)| *ε := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_smul,one_smul,← add_assoc]
    refine (abs_sub_le _ (f (p+(n:ℤ) • v)) _).trans ((add_le_add (h _ _ hv) ih).trans_eq ?_)
    push_cast
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
    ring
  | pred n ih =>
    rw [sub_smul,one_smul,← add_sub_assoc]
    refine (abs_sub_le _ (f (p+(-(n:ℤ)) • v)) _).trans
      ((add_le_add (h.back _ _ hv) ih).trans_eq ?_)
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n:ℝ) - 1 ≤ 0),
      abs_of_nonpos (by simp : -(n:ℝ) ≤ 0)]
    ring

theorem axis (p : G) (u v : ℤ) :
    |f (p+(u • x + v • y))-f p| ≤ (|(u:ℝ)|+|(v:ℝ)|)*ε := by
  rw [← add_assoc,add_mul,add_comm (|(_ : ℝ)| *ε)]
  exact (abs_sub_le _ (f (p+u • x)) _).trans
    (add_le_add (h.zstep _ y (.inr rfl) _) (h.zstep _ x (.inl rfl) _))

theorem move_y (p : G) (σ : ℕ → Bool) (i j : ℕ) (le : i ≤ j) :
    |f (p+drift y σ j)-f (p+drift y σ i)| ≤ ((j:ℝ)-i)*ε := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [drift,← add_assoc]
    refine (abs_sub_le _ (f (p+drift y σ j)) _).trans
      ((add_le_add (h.signed _ _ (.inr rfl) _) ih).trans_eq ?_)
    push_cast; ring

theorem layers (p : G) (σ : ℕ → Bool) (i j : ℕ) :
    |f (p+drift y σ i)-f (p+drift y σ j)| ≤ |(i:ℝ)-j| *ε := by
  rcases le_total i j with le|le
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le) : 0 ≤ (j:ℝ)-i)]
    exact h.move_y p σ i j le
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le) : 0 ≤ (i:ℝ)-j)]
  exact h.move_y p σ j i le

theorem reflect (z : G) : Grad x y ε (fun t => f (z-t)) := by
  intro p v hv
  dsimp only
  rw [← sub_sub]
  exact h.back _ _ hv

theorem jump_coord (σ : ℕ → Bool) (k : ℕ) (p q : Raw) :
    |f (coord x y σ k p)-f (coord x y σ k q)| ≤
      (|(↑(p.1-q.1-(p.2-q.2)):ℝ)|+|(↑(p.1-q.1+(p.2-q.2)):ℝ)|)*ε := by
  have t : coord x y σ k p = coord x y σ k q + proj x y (p-q) := by
    rw [← coord_add,add_sub_cancel]
  rw [t]
  exact h.axis _ _ _

end Grad

end
end DiamondDimerizationEntropy.Mesh
