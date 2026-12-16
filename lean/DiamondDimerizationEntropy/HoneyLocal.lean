module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyLocal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyBoard
public import DiamondDimerizationEntropy.PairBoard
public import DiamondDimerizationEntropy.PairGibbs
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
variable {n : ℕ} [NeZero n]

def out (W : Board n) (x y : Fin n) : Fin 4 → Bool :=
  ![pick (W.1 y.succ) x && !(W.2 y).2 x,(W.2 y).2 x,!(pick (W.1 y.succ) x),false]

def inp (W : Board n) (x y : Fin n) : Fin 4 → Bool :=
  ![out W x y 0,before (W.2 y) x,!(pick (W.1 y.castSucc) x),false]

private theorem ports (s t u v : Bool) :
    ((u = true → s = true) ∧ amount s u v = t.toNat) ↔
    PairGraph.total ![s && !u,u,!s,false] = 1 ∧
    PairGraph.total ![s && !u,v,!t,false] = 1 := by
  cases s <;> cases t <;> cases u <;> cases v <;> decide

theorem local_iff (W : Board n) :
    Valid W ↔ ∀ x y, PairGraph.total (out W x y) = 1 ∧ PairGraph.total (inp W x y) = 1 := by
  have e (x y : Fin n) := ports (pick (W.1 y.succ) x) (pick (W.1 y.castSucc) x)
    ((W.2 y).2 x) (before (W.2 y) x)
  constructor
  · intro g x y
    exact (e x y).mp ⟨fun h => decide_eq_true ((g y).1 x h),(g y).2 x⟩
  · intro g y
    exact ⟨fun x h => of_decide_eq_true (((e x y).mpr (g x y)).1 h),
      fun x => ((e x y).mpr (g x y)).2⟩

theorem costs (W : Board n) (h : PairGraph.Tilt) (g : Valid W) :
    Real.exp (∑ y, ∑ x, ∑ i : Fin 4, h i * ((out W x y i).toNat : ℝ)) =
    Real.exp ((n:ℝ)^2*h 2) * cost (Real.exp (h 0 - h 2)) (Real.exp (h 1 - h 2)) W := by
  let f := fun (y x : Fin n) => if x ∈ W.1 y.succ then
    (if (W.2 y).2 x then h 1 - h 2 else h 0 - h 2) else 0
  have e (y x : Fin n) : (∑ i : Fin 4, h i * ((out W x y i).toNat : ℝ)) =
      h 2 + f y x := by
    rw [Fin.sum_univ_four]
    by_cases hx : x ∈ W.1 y.succ
    · cases hu : (W.2 y).2 x <;> simp [out,pick,hx,hu,f]
    · have hu := Bool.eq_false_iff.mpr (fun he => hx ((g y).1 x he))
      simp [out,pick,hx,hu,f]
  simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.exp_add,sq,mul_assoc]
  congr 1
  unfold cost
  rw [Real.exp_sum]
  refine prod_congr rfl fun y _ => ?_
  rw [Real.exp_sum]
  unfold weight
  refine prod_congr rfl fun x _ => ?_
  unfold f
  split_ifs <;> simp

end DiamondDimerizationEntropy.Honey
