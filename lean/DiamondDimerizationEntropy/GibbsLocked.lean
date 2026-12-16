module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsLocked.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsFreeze
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology Real
noncomputable section

def Locked (D : Finset Cell) (X : Bits) := ∀ x ∈ D, X (x,3) = false

instance lockedDec (D : Finset Cell) (X : Bits) : Decidable (Locked D X) := by
  unfold Locked
  infer_instance

def lockSum (D : Finset Cell) (h : Tilt) :=
  ∑ X : Table diamond D, if Locked D X.val then exp (energy D h X.val) else 0

theorem lock_pos (D : Finset Cell) (h : Tilt) : 0 < lockSum D h := by
  let X := clip D (fun e => decide (e.2 = 0))
  have s : Sample diamond D X := by
    refine ⟨?_,fun e he => by simp only [X,clip,he,ite_false]⟩
    intro v hv
    have e : row diamond X v = fun i => decide (i = 0) := by
      funext i
      simp only [row,Function.comp_apply,X,clip,socket_mem diamond D hv i,ite_true]
      rfl
    rw [e]
    decide +kernel
  have l : Locked D X := fun x hx => by simp [X,clip,hx]
  refine sum_pos' (fun Y _ => ?_) ⟨⟨X,s⟩,mem_univ _,?_⟩
  · split
    · exact (exp_pos _).le
    · exact le_rfl
  · rw [ite_eq_left l]
    exact exp_pos _

private theorem boost_term (D : Finset Cell) (h : Tilt) (X : Bits) :
    Tendsto (fun t => exp (energy D (boost h t) X)) atTop
      (𝓝 (if Locked D X then exp (energy D h X) else 0)) := by
  have e (t : ℝ) : energy D (boost h t) X =
      energy D h X - t*totalAt D 3 X := by
    simp only [energy,boost,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      mem_univ,ite_true,totalAt,← mul_sum]
    ring
  simp only [e]
  split
  next l =>
    have eq : totalAt D 3 X = 0 := sum_eq_zero fun x hx => by simp [flow,l x hx]
    simp only [eq,mul_zero,sub_zero]
    exact tendsto_const_nhds
  next l =>
    unfold Locked at l
    push Not at l
    obtain ⟨x,hx,hf⟩ := l
    have lt : 0 < totalAt D 3 X := by
      refine sum_pos' (fun y _ => ?_) ⟨x,hx,?_⟩
      · unfold flow; positivity
      · simp [flow,hf]
    have big := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_mul_const lt
    simpa only [Function.comp_def,id_eq,sub_eq_add_neg,exp_add,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp big).const_mul (exp (energy D h X))

theorem boost_limit (n : ℕ) (h : Tilt) :
    Tendsto (fun t => pressure n (boost h t)) atTop
      (𝓝 (Real.log (lockSum (cube 0 n) h) / vol n)) := by
  let D := cube 0 n
  have lim : Tendsto (fun t => ∑ X : Table diamond D,
      exp (energy D (boost h t) X.val)) atTop (𝓝 (lockSum D h)) :=
    tendsto_finsetSum _ fun X _ => boost_term D h X.val
  exact (lim.log (lock_pos D h).ne').div_const (vol n)

end
end DiamondDimerizationEntropy.PairGraph
