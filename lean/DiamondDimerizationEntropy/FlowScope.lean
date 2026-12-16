module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowScope.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowAnnulus
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (l r : E → V)

def scope (I O : Finset V) := between l I O ∪ border l r I ∪ border l r O

def mask (I O : Finset V) (q : E → ℝ) (e : E) :=
  if e ∈ scope l r I O then q e else 0

section
variable [Fintype V] {I J D K O : Finset V} {u v : V → ℝ} {k n : ℕ}

private theorem off_scope (a : Annulus l r I J D K O u v k n) {e : E}
    (he : e ∉ scope l r I O) : u (r e) = u (l e) ∧ v (r e) = v (l e) := by
  simp only [scope,mem_union,mem_border,not_or,not_not] at he
  by_cases hi : l e ∈ I
  · have hr := he.1.2.mp hi
    rw [a.full _ hi,a.full _ hr,a.start _ (a.dk (a.jd (a.ij hi))),
      a.start _ (a.dk (a.jd (a.ij hr)))]
    exact ⟨rfl,rfl⟩
  · have ho : l e ∉ O := fun h => he.1.1 (mem_filter.mpr ⟨mem_univ _,hi,h⟩)
    have hr : r e ∉ O := mt he.2.mpr ho
    have sub := a.jd.trans (a.dk.trans a.ko)
    rw [a.final _ ho,a.final _ hr,a.vanish _ (fun h => ho (sub h)),
      a.vanish _ (fun h => hr (sub h))]
    exact ⟨rfl,rfl⟩

theorem err_mask_in (a : Annulus l r I J D K O u v k n) (q : E → ℝ) (S : Finset V) :
    err l r u (mask l r I O q) S = err l r u q S := by
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ scope l r I O
  · simp [mask,he]
  · simp [(off_scope l r a he).1]

theorem err_mask_out (a : Annulus l r I J D K O u v k n) (q : E → ℝ) (S : Finset V) :
    err l r v (mask l r I O q) S = err l r v q S := by
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ scope l r I O
  · simp [mask,he]
  · simp [(off_scope l r a he).2]

end

theorem mask_error (I O S : Finset V) (q x : E → ℝ) {c : ℝ}
    (bound : ∀ e, |q e*x e| ≤ c) :
    |∑ e, if r e ∈ S then mask l r I O q e*x e else 0| ≤
      |∑ e, if l e ∈ S ∧ e ∈ between l I O then q e*x e else 0| +
      (((border l r S ∩ between l I O).card : ℝ) + (border l r I).card +
        (border l r O).card)*c := by
  let F := fun e => if r e ∈ S then mask l r I O q e*x e else 0
  let G := fun e => if l e ∈ S ∧ e ∈ between l I O then q e*x e else 0
  have count (A : Finset E) : (A.card : ℝ)*c = ∑ e, if e ∈ A then c else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  change |∑ e, F e| ≤ |∑ e, G e| + _
  rw [add_comm (|∑ e, G e|)]
  have triangle := abs_sub_le (∑ e, F e) (∑ e, G e) 0
  simp only [sub_zero] at triangle
  refine triangle.trans ?_
  · simp only [← sum_sub_distrib,add_mul,count,← sum_add_distrib]
    refine add_le_add_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)) _
    have hc := (abs_nonneg _).trans (bound e)
    have point : |F e-G e| ≤ c := by
      unfold F G mask
      split_ifs <;> simp only [zero_mul,sub_self,sub_zero,zero_sub,abs_neg,abs_zero] <;>
        first | exact bound e | exact hc
    by_cases hi : e ∈ border l r I
    · simp only [hi,ite_true]
      exact point.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left
        (by split <;> first | exact hc | exact le_rfl)) (by split <;> first | exact hc | exact le_rfl))
    by_cases ho : e ∈ border l r O
    · simp only [hi,ho,ite_true,ite_false,add_zero]
      exact point.trans (le_add_of_nonneg_left (by split <;> first | exact hc | exact le_rfl))
    simp only [hi,ho,ite_false,add_zero]
    split
    · exact point
    · rename_i he
      have eq : F e = G e := by
        by_cases hb : e ∈ between l I O
        · have same : l e ∈ S ↔ r e ∈ S := by
            by_contra hn
            exact he (mem_inter.mpr ⟨(mem_border l r).mpr hn,hb⟩)
          simp [F,G,mask,scope,hb,same]
        · simp only [F,G,mask,scope,mem_union,hi,ho,hb]
          simp
      simp [eq]

end
end DiamondDimerizationEntropy.FlowHall
