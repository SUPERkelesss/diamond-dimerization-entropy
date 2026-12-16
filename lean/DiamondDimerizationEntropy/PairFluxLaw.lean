module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairFluxLaw.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairDart
public import DiamondDimerizationEntropy.DartEnergy
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

variable (σ : Stack) (D : Finset Cell) {q : Double} {d : Labels}
  (r : Routing σ D q d) (u : Dart → ℝ) {ε : ℝ} (he : 0 ≤ ε)
  (flip : ∀ e, u (e,false) = -u (e,true))
  (off : ∀ e, q e ≠ 1 → u (e,true) = 0)
  (step : ∀ x, |u (turn σ D r x)-u x| ≤ ε)
include he flip off step

theorem vertex_flux (v : Node) (hv : v ∈ nodes D) :
    |∑ i, u (socket σ v i,true)| ≤ 2*ε := by
  let M := mate (lit (row σ q v)) (d v)
  let f := fun i => u (socket σ v i,true)
  obtain ⟨inv,moves⟩ := valid_mate (r.1 v hv)
  have pair (i : Fin 4) : |f (M i) + f i| ≤ ε := by
    by_cases h : q (socket σ v i) = 1
    · have p := step (socket σ v i,v.2)
      simp only [turn_apply,advance,arc_socket σ D hv] at p
      unfold f M
      cases e : v.2
      · rw [e] at p
        simpa only [Bool.not_false,flip,sub_neg_eq_add] using p
      · rw [e] at p
        simpa only [Bool.not_true,flip,neg_sub_left,abs_neg,add_comm] using p
    · have fixed : M i = i := by
        by_contra ne
        exact h (of_decide_eq_true ((moves i).mp ne))
      rw [fixed,show f i = 0 from off _ h,add_zero,abs_zero]
      exact he
  have eq : (∑ i, f (M i)) = ∑ i, f i := Equiv.sum_comp (⟨M,M,inv,inv⟩ : Equiv.Perm _) f
  have le := (abs_sum_le_sum_abs (fun i => f (M i) + f i) univ).trans
    (sum_le_sum fun i _ => pair i)
  rw [sum_add_distrib,eq,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  change |∑ i, f i| ≤ _
  norm_num at le
  linarith

theorem cell_flux (x : Cell) (hx : x ∈ D) :
    |(∑ i, u ((x,i),true)) - ∑ i, u ((src σ i x,i),true)| ≤ 4*ε := by
  have a := vertex_flux σ D r u he flip off step (x,false) ((mem_nodes D _).mpr hx)
  have b := vertex_flux σ D r u he flip off step (x,true) ((mem_nodes D _).mpr hx)
  exact (abs_sub _ _).trans ((add_le_add a b).trans_eq (by ring))

end DiamondDimerizationEntropy.PairGraph
