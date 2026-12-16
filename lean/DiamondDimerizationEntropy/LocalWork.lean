module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalWork.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalReplace

/-! Discrete integration by parts. On the affine part of the
potential, the full change of the slow reward equals the transverse
force paired with the tangential current change. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {T : ℕ} {U : Flow G}

theorem parts (f q : G → ℝ) (y : G) :
    dot f (diff y q) = dot (f-slide y f) q := by
  have e : dot f (slide (-y) q) = dot (slide y f) q := by rw [dot_slide,neg_neg]
  rw [dot,dot] at e
  simp only [dot,diff,mul_sub,sub_mul,expect_sub_distrib,Pi.sub_apply,slide,← sub_eq_add_neg] at e ⊢
  rw [e]

theorem work_step (d : U.Div x y 1 T) (f : G → ℝ) {k : ℕ} (hk : k < T) :
    dot f (U.b k) - dot f (U.b (k+1)) =
      dot (f-slide x f) (U.j k) + dot (f-slide y f) (U.q k) := by
  rw [← parts,← parts]
  simp only [dot,d k hk,mul_add,one_mul,expect_add_distrib,add_sub_cancel_left]

theorem work (d : U.Div x y 1 T) (f : G → ℝ) :
    gain U f - dot f (U.b T) =
      ∑ k ∈ range T, (dot (f-slide x f) (U.j k) + dot (f-slide y f) (U.q k)) := by
  have e := tel_nat (fun k => dot f (U.b k)) (Nat.zero_le T)
  rw [Nat.Ico_zero_eq_range] at e
  exact e.symm.trans (sum_congr rfl fun k hk => work_step d f (mem_range.mp hk))

variable {N M : ℕ} [NeZero N] [NeZero M]

theorem work_vert {W : Flow (Rect N M)} (d : W.Div (east N M) (north N M) 1 T)
    (f : ZMod M → ℝ) :
    gain W (vertical N f) - dot (vertical N f) (W.b T) =
      ∑ k ∈ range T, 𝔼 p, (f p.2-f (p.2+1))*W.q k p := by
  rw [work d]
  simp [dot,vertical,slide,east,north]

def AffineOn (f χ : ZMod M → ℝ) (g : ℝ) := ∀ y, χ y ≠ 0 → f y - f (y+1) = g

theorem work_gain {U : Flow (ZMod M)} {V : Flow (ZMod N)} {χ f : ZMod M → ℝ}
    {t : ℕ} {B g : ℝ} (u : U.Div 0 1 1 t) (v : V.Div 1 0 1 t) (tp : ∀ x, V.b t x = B)
    (ff : AffineOn f χ g) :
    gain (insertFlow U V χ t B) (vertical N f) - gain U f =
      ∑ k ∈ range t, 𝔼 p : Rect N M, χ p.2*(g*(V.q k p.1-U.q k p.2)) := by
  have a := work_vert (insert_div u v tp χ) f
  have b : (extendX N U).Div (east N M) (north N M) 1 t := by
    intro k hk p
    simpa [extendX,vertical,east,north,diff] using u k hk p.2
  have eq : (insertFlow U V χ t B).b t = (extendX N U).b t :=
    funext fun p => insert_top tp le_rfl U χ p
  have d : gain (extendX N U) (vertical N f) = gain U f := by
    rw [gain,gain,avg_rect]
    simp only [extendX,vertical,Fintype.expect_const]
  rw [eq] at a
  rw [← d,← sub_sub_sub_cancel_right _ _ (dot (vertical N f) ((extendX N U).b t)),
    a,work_vert b,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun p _ => ?_
  simp only [insertFlow,ite_eq_left (mem_range.mp hk),extendX,vertical]
  by_cases h : χ p.2 = 0
  · simp [h]
  rw [ff _ h]
  ring

end
end DiamondDimerizationEntropy.Localize
