module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairSign.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairDarts
public import DiamondDimerizationEntropy.PairPaint
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def sign (z : Pair) (x : Dart) : ℝ := if z.x x.1 = x.2 then 1 else -1

theorem sign_step (σ : Stack) (D : Finset Cell) {z : Pair} (g : Good σ D z)
    (x : Dart) (active : z.level x.1 = 1) (h : endAt σ x.2 x.1 ∈ nodes D) :
    sign z (turn σ D (g.routing σ D) x) = sign z x := by
  have ne := ((g.routing σ D).moves σ D x.2 x.1).mpr ⟨h,active⟩
  have flip : z.x (arc σ D z.level z.d x.2 x.1) ≠ z.x x.1 := by
    cases he : x.2
    · rw [he] at ne
      exact (g.painted σ D).1 _ ne
    · rw [he] at ne
      exact (g.painted σ D).2 _ ne
  have aux (a b t : Bool) (n : a ≠ b) :
      (if a = !t then (1:ℝ) else -1) = if b = t then 1 else -1 := by
    cases a <;> cases b <;> cases t <;> simp_all only [ne_eq,not_true_eq_false] <;> rfl
  exact aux _ _ x.2 flip

theorem signed_sum (σ : Stack) (D : Finset Cell) (z : Pair) :
    (∑ x ∈ darts σ D, sign z x * rise z.level x) =
      2 * ∑ y ∈ vertical σ D, (flow z.x (y,3)-flow z.y (y,3)) := by
  have pair (e : Wire) : (∑ t : Bool, sign z (e,t) * rise z.level (e,t)) =
      if e.2 = 3 then 2 * (flow z.x e-flow z.y e) else 0 := by
    rw [Fintype.sum_bool]
    by_cases hi : e.2 = 3
    · simp only [sign,rise,Pair.level,flow,hi]
      cases z.x e <;> cases z.y e <;> norm_num [mixed]
    · simp [rise,hi]
  rw [darts,sum_product]
  simp_rw [pair]
  rw [← sum_filter,mul_sum]
  symm
  refine sum_bij' (fun x _ => (x,3)) (fun e _ => e.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_vertical σ D x).mp hx,rfl⟩
  · rintro ⟨x,i⟩ he
    obtain ⟨hx,hi⟩ := mem_filter.mp he
    change i = 3 at hi
    subst i
    exact (mem_vertical σ D x).mpr hx
  · intro _ _; rfl
  · intro e he
    exact Prod.ext rfl (mem_filter.mp he).2.symm
  · intro _ _; rfl

end
end DiamondDimerizationEntropy.PairGraph
