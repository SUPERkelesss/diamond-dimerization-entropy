module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsVertex.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsDomain
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

private theorem constant_sample (D : Finset Cell) (h : Tilt) (x : Row) (e : total x = 1) :
    ∃ Y : Table diamond D, energy D h Y.val = work h (fun i => ((x i).toNat : ℝ)) * D.card := by
  let X : Bits := fun p => if p ∈ edges diamond D then x p.2 else false
  have hx : Sample diamond D X := by
    constructor
    · intro v hv
      have eq : row diamond X v = x := by
        funext i
        simp only [row,Function.comp_apply,X,ite_eq_left (socket_mem diamond D hv i),socket_snd]
      rwa [eq]
    · intro p hp
      exact ite_eq_right hp
  refine ⟨⟨X,hx⟩,?_⟩
  unfold energy
  rw [sum_congr rfl (g := fun _ => work h (fun i => ((x i).toNat : ℝ))) (fun y hy => ?_),
    sum_const,nsmul_eq_mul,mul_comm]
  refine sum_congr rfl fun i _ => ?_
  have mem : (y,i) ∈ edges diamond D := (mem_edges diamond D _).mpr (.inl hy)
  simp only [flow,X,ite_eq_left mem]

private theorem energy_lower (D : Finset Cell) (h : Tilt) (X : Table diamond D) :
    energy D h X.val ≤ freeLog D h := by
  rw [freeLog,Real.le_log_iff_exp_le (part_pos _ _ _)]
  exact single_le_sum (f := fun Y : Table diamond D => Real.exp (energy D h Y.val))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ X)

theorem vertex_lower (h : Tilt) (x : Row) (e : total x = 1) :
    work h (fun i => ((x i).toNat : ℝ)) ≤ bulkP h := by
  apply le_ciInf
  intro n
  obtain ⟨Y,eq⟩ := constant_sample (cube 0 n) h x e
  exact (le_div_iff₀ (vol_pos n)).mpr (eq.symm.trans_le (energy_lower _ h Y))

theorem support_zero (h a : Tilt) (ha : a ∈ domain) : work h a ≤ bulkP h := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h univ_nonempty
  let x : Row := fun k => decide (k = i)
  have bit (k : Fin 4) : (x k).toNat = if k = i then 1 else 0 := by
    by_cases hk : k = i <;> simp [x,hk]
  have one : total x = 1 := by simp [total,bit]
  have hu := vertex_lower h x one
  simp [work,bit] at hu
  refine le_trans ?_ hu
  calc
    _ ≤ ∑ k, h i * a k := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hi k hk) (ha.1 k).1
    _ = _ := by rw [← mul_sum,ha.2,mul_one]

end DiamondDimerizationEntropy.PairGraph
