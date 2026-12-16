module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowBoundary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowCut
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Linarith

/-! An interior minimizing cut cannot have arbitrarily thin fingers. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (l r : E → V)

def border (S : Finset V) := univ.filter (fun e => ¬(l e ∈ S ↔ r e ∈ S))

def touch (S : Finset V) := univ.filter (fun e => l e ∈ S ∨ r e ∈ S)

def Minimum (b : V → ℝ) (lo hi : E → ℝ) (S : Finset V) :=
  ∀ T, test l r b lo hi S ≤ test l r b lo hi T

def margin (lo hi h : E → ℝ) (δ : ℝ) (k : ℕ) (e : E) :=
  lo e + δ ≤ h e ∧ h e + δ ≤ hi e ∧ hi e - lo e ≤ k*δ

variable {b : V → ℝ} {lo hi h : E → ℝ} {A B S : Finset V} {δ : ℝ} {k : ℕ}

omit [Fintype V] in
@[simp] theorem mem_border {e : E} {D : Finset V} :
    e ∈ border l r D ↔ ¬(l e ∈ D ↔ r e ∈ D) := by simp [border]

omit [Fintype V] in
@[simp] theorem mem_touch {e : E} {D : Finset V} :
    e ∈ touch l r D ↔ l e ∈ D ∨ r e ∈ D := by simp [touch]

theorem border_compl (S : Finset V) : border l r Sᶜ = border l r S := by
  ext e
  simp
  tauto

theorem test_compl (hb : ∑ v, b v = 0) (S : Finset V) :
    test l r (-b) (-hi) (-lo) Sᶜ = test l r b lo hi S := by
  have e : ∑ v ∈ Sᶜ, (-b) v = ∑ v ∈ S, b v := by
    simp only [Pi.neg_apply,sum_neg_distrib]
    linarith [sum_add_sum_compl S b]
  rw [test,test,e]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases x : l i ∈ S <;> by_cases y : r i ∈ S <;> simp [edgeMax,x,y]

theorem Minimum.compl (hb : ∑ v, b v = 0) (m : Minimum l r b lo hi S) :
    Minimum l r (-b) (-hi) (-lo) Sᶜ := by
  intro T
  rw [test_compl l r hb,← compl_compl T,test_compl l r hb]
  exact m _

omit [Fintype V] in
theorem div_neg (h : E → ℝ) : div l r (-h) = -div l r h := by
  funext v
  simp only [div,Pi.neg_apply,← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

omit [Fintype V] [Fintype E] in
theorem margin.neg {e : E} (hm : margin lo hi h δ k e) : margin (-hi) (-lo) (-h) δ k e := by
  simp only [margin,Pi.neg_apply] at *
  obtain ⟨_,_,_⟩ := hm
  exact ⟨by linarith,by linarith,by linarith⟩

omit [Fintype V] in
theorem test_at (d : div l r h = b) (lo hi : E → ℝ) (S : Finset V) :
    test l r b lo hi S = ∑ e, (edgeMax l r lo hi S e - incidence l r S e*h e) := by
  rw [test_split l r _ _ _ h,d]
  simp

omit [Fintype V] in
theorem Minimum.local (d : div l r h = b) (m : Minimum l r b lo hi S)
    (hp : 0 < δ) (sub : B ⊆ S)
    (thick : ∀ e ∈ touch l r B, margin lo hi h δ k e)
    (next : ∀ e ∈ border l r B, l e ∈ S → r e ∈ S → e ∈ touch l r A) :
    (border l r B).card ≤ k * (touch l r A).card := by
  let a (X : Finset V) (e : E) := edgeMax l r lo hi X e - incidence l r X e*h e
  have sum : (∑ e, a (S \ B) e) + δ * (border l r B).card ≤
      (∑ e, a S e) + (k:ℝ)*δ*(touch l r A).card := by
    have count (p : E → Prop) [DecidablePred p] (c : ℝ) :
        c * ((univ.filter p).card : ℝ) = ∑ e, if p e then c else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rw [border,touch,count,count,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have iz : (0:ℝ) ≤ if l e ∈ A ∨ r e ∈ A then (k:ℝ)*δ else 0 := by
      split <;> positivity
    by_cases o : l e ∈ B ∨ r e ∈ B
    · obtain ⟨hl,hu,hk⟩ := thick e (by simpa using o)
      have hn : ¬ (l e ∈ B ↔ r e ∈ B) → l e ∈ S → r e ∈ S → l e ∈ A ∨ r e ∈ A :=
        fun be hs ht => (mem_touch l r).mp (next e ((mem_border l r).mpr be) hs ht)
      have le : l e ∈ B → l e ∈ S := @sub _
      have re : r e ∈ B → r e ∈ S := @sub _
      by_cases lb : l e ∈ B <;> by_cases rb : r e ∈ B <;>
        by_cases ls : l e ∈ S <;> by_cases rs : r e ∈ S <;>
        simp_all only [a,edgeMax,incidence,mem_sdiff,iff_true,iff_false,
          not_true_eq_false,not_false_eq_true,or_false,or_true,
          and_true,and_false,ite_true,ite_false,
          imp_false,true_implies,false_implies,sub_zero,zero_sub,one_mul,zero_mul] <;>
        linarith
    · push Not at o
      simp only [a,edgeMax,incidence,mem_sdiff,o.1,o.2,not_false_eq_true,and_true,
        iff_self,not_true_eq_false,ite_false,add_zero]
      exact le_add_of_nonneg_right iz
  have compare := m (S \ B)
  rw [test_at l r d,test_at l r d] at compare
  change (∑ e, a S e) ≤ ∑ e, a (S \ B) e at compare
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ hp
  linarith

end

end DiamondDimerizationEntropy.FlowHall
