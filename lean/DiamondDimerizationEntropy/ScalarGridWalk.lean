module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridWalk.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridPotential

/-! Separate Lipschitz bounds on the horizontal and vertical steps give the anisotropic estimate between arbitrary lattice nodes. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

theorem natural_steps {f : ℕ → ℝ} {D : ℝ} (h : ∀ i, |f (i+1)-f i| ≤ D) (i k : ℕ) :
    |f i - f k| ≤ D*|(i:ℝ)-k| := by
  wlog e : i ≤ k generalizing i k
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact this k i (le_of_not_ge e)
  rw [← tel_nat f e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => D)
    (fun j _ => (abs_sub_comm _ _).trans_le (h j))).trans_eq ?_)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub e,abs_sub_comm (i:ℝ),
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e)),mul_comm]

theorem integer_steps {f : ℤ → ℝ} {D : ℝ} (h : ∀ i, |f (i+1)-f i| ≤ D) (i k : ℤ) :
    |f i - f k| ≤ D*|(i:ℝ)-k| := by
  wlog e : i ≤ k generalizing i k
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact this k i (le_of_not_ge e)
  obtain ⟨m,hm⟩ := show ∃ m : ℕ, k = i + m from ⟨(k-i).toNat,by omega⟩
  subst k
  have s := natural_steps (f := fun j => f (i+j)) (fun j => by
    simpa only [Nat.cast_succ,← add_assoc] using h (i+j)) 0 m
  simpa [abs_sub_comm] using s

theorem Valid.walk (v : Valid a b B t J) (hb : 0 ≤ b) (x y : ℤ) (k l : ℕ) :
    |height t J B x k - height t J B y l| ≤
      a*|(x:ℝ)/N-(y:ℝ)/N| + b*|coord N k-coord N l| := by
  have p (i : ℤ) : |height t J B (i+1) k-height t J B i k| ≤ a/N := by
    have h : height t J B (i+1) k-height t J B i k = J.b (min k t) i/N := by
      rcases le_total k t with h|h
      · rw [min_eq_left h,v.dx _ h]
      rw [min_eq_right h,height_end _ _ _ h,height_end _ _ _ h,v.dx _ le_rfl]
    rw [h,abs_div,abs_of_pos (res_pos N)]
    exact div_le_div_of_nonneg_right (v.bd _ (min_le_right _ _) _) (res_pos N).le
  have q (j : ℕ) : |height t J B y (j+1)-height t J B y j| ≤ b/N := by
    rcases lt_or_ge j t with h|h
    · rw [abs_sub_comm,height_up _ _ _ _ h,abs_div,abs_of_pos (res_pos N)]
      exact div_le_div_of_nonneg_right (v.jd _ h _) (res_pos N).le
    rw [height_end _ _ _ (h.trans (Nat.le_succ j)),height_end _ _ _ h,sub_self,abs_zero]
    exact div_nonneg hb (res_pos N).le
  refine (abs_sub_le _ (height t J B y k) _).trans ((add_le_add (integer_steps (f := fun x => height t J B x k) p x y)
    (natural_steps q k l)).trans_eq ?_)
  rw [coord,coord,← sub_div,← sub_div,abs_div,abs_div,abs_of_pos (res_pos N)]
  ring

end
end DiamondDimerizationEntropy.ScalarGrid
