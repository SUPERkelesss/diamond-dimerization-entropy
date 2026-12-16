module

public import DiamondDimerizationEntropy.TranslationGraph
import Mathlib.Tactic.FinCases

/-! The usual equal-sided boxes as a test family of translation quotients. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 PhysicalBoxes TorusGeometry Layers NetworkCopies ClosedIce
noncomputable section

variable {T : Type} (P : Pattern T)
abbrev Rect (n : ℕ) := ZMod n × Q n n

def rect (n : ℕ) : Cell →+ Rect n where
  toFun x := (x.2.2,x.1,x.2.1)
  map_zero' := by simp
  map_add' := by intro a b; simp

theorem cast_injective {m n : ℕ} (h : 2*m < n) {x y : ℤ} (a : |x| ≤ m) (b : |y| ≤ m)
    (e : (x : ZMod n) = (y : ZMod n)) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  by_contra d
  have p := Int.natAbs_le_of_dvd_ne_zero e (sub_ne_zero.mpr (Ne.symm d))
  rw [abs_le] at a b
  omega

theorem rect_embedded {m n : ℕ} (h : 2*m < n) : Embedded (rect n) m := by
  intro x a y b e
  simp only [Finset.mem_coe,mem_cube,Prod.fst_zero,Prod.snd_zero,sub_zero] at a b
  change ((x.2.2 : ZMod n),(x.1 : ZMod n),(x.2.1 : ZMod n)) =
    ((y.2.2 : ZMod n),(y.1 : ZMod n),(y.2.1 : ZMod n)) at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨hz,hx,hy⟩ := e
  exact Prod.ext (cast_injective h a.1 b.1 hx) (Prod.ext (cast_injective h a.2.1 b.2.1 hy)
    (cast_injective h a.2.2 b.2.2 hz))

variable (T : Type) (n : ℕ) [NeZero n] in
def reorder : Site T n n n ≃ Rect n × T where
  toFun x := ((ZMod.finEquiv n x.1.1,x.2),x.1.2)
  invFun x := (((ZMod.finEquiv n).symm x.1.1,x.2),x.1.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem rect_graph (n : ℕ) [NeZero n] :
    graph P n n n = rename (reorder T n) (wire P (rect n)) := by
  apply Equiv.ext
  rintro ⟨⟨⟨i,d⟩,⟨x,y⟩⟩,k⟩
  rw [rename_apply]
  apply ((reorder T n).prodCongr (Equiv.refl (Fin 4))).injective
  cases k using Fin.cases
  · simp only [graph,route,Equiv.coe_fn_mk,Fin.cases_zero]
    cases hc : P.carry d <;>
      simp [next,hc,finRotate_apply,reorder,wire_apply,delta,phase,rect,e3]
  rename_i k
  simp only [graph,route,Equiv.coe_fn_mk,Fin.cases_succ]
  fin_cases k <;> cases hs : P.sign d <;>
    simp [offsets,hs,positive,negative,reverse,step,Equiv.addRight,
      reorder,wire_apply,delta,phase,rect,e1,e2,Fin.succ]

theorem rect_rate [Fintype T] [DecidableEq T] (n : ℕ) [NeZero n] :
    rate P (rect n) = BoxRates.rate P n n n := by
  rw [rate,BoxRates.rate_eq,rect_graph,count_rename]
  simp only [Rect,Q,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring

end
end DiamondDimerizationEntropy.Translation
