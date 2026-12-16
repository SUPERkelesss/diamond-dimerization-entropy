module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowSplit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowCut
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

theorem split_test {V E : Type} [Fintype E] [DecidableEq V] (l r : E → V)
    {b : V → ℝ} {lo hi f g : E → ℝ} (df : div l r f = b) (dg : div l r g = b)
    (D S : Finset V)
    (inner : ∀ e, l e ∈ D → lo e ≤ f e ∧ f e ≤ hi e)
    (outer : ∀ e, l e ∉ D → lo e ≤ g e ∧ g e ≤ hi e)
    (phase : ∃ a : Prop, ∀ e, ¬(l e ∈ D ↔ r e ∈ D) → (r e ∈ S ↔ a)) :
    0 ≤ test l r b lo hi S := by
  classical
  obtain ⟨a,ha⟩ := phase
  let A : ℝ := if a then 1 else 0
  let w := fun e => if l e ∈ D then f e else g e
  have zero (T : Finset V) : ∑ e, incidence l r T e * (f-g) e = 0 := by
    rw [← divergence_sum,div_sub,df,dg,sub_self]
    simp
  have iden (e : E) : incidence l r S e * w e =
      incidence l r S e * g e + (incidence l r (S ∩ D) e * (f-g) e -
        A * (incidence l r D e * (f-g) e)) := by
    by_cases hl : l e ∈ D <;> by_cases hr : r e ∈ D
    · simp [w,incidence,hl,hr]; ring
    · have eq := ha e (by simp [hl,hr])
      simp [w,incidence,hl,hr,eq,A]
      split_ifs <;> ring
    · have eq := ha e (by simp [hl,hr])
      simp [w,incidence,hl,hr,eq,A]
      split_ifs <;> ring
    · simp [w,incidence,hl,hr]
  have net : ∑ e, incidence l r S e * w e = ∑ v ∈ S, b v := by
    simp only [iden,sum_add_distrib,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero,add_zero]
    rw [← divergence_sum,dg]
  rw [test,← net,← sum_sub_distrib]
  refine sum_nonneg fun e _ => ?_
  have hw : lo e ≤ w e ∧ w e ≤ hi e := by
    by_cases h : l e ∈ D
    · simpa only [w,h,↓reduceIte] using inner e h
    · simpa only [w,h,↓reduceIte] using outer e h
  simpa only [zero_mul] using edge_margin l r (δ := 0) (e := e) (lo := lo) (hi := hi)
    (f := w) (by simpa using hw.1) (by simpa using hw.2) S

end DiamondDimerizationEntropy.FlowHall
