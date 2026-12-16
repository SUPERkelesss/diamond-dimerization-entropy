module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridUniform.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridQuiet

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3

theorem quiet_uniform (σ : Stack) {l r : Cell} {m N : ℕ} (width : Width l r m N)
    {q : Wire → ℝ} {ε : ℝ} (he : 0 ≤ ε) {d : ℕ}
    (test : ∀ i : Tag, ∀ x ∈ pad l r m \ box l r,
      |(∑ y ∈ cube 0 d, osc σ i q (x+y))/((2*(d:ℝ)+1)^3)| ≤ ε) :
    Quiet σ (pad l r m \ box l r) d (ε*N^3) q := by
  have card : (pad l r m \ box l r).card ≤ N^3 := by
    refine (card_le_card sdiff_subset).trans ?_
    simp only [pad,box,down,up,card_product,Int.card_Icc]
    unfold Width at width
    rw [pow_succ,sq, Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  intro i
  refine (sum_le_sum (test i)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card) he

theorem Quiet.mono (σ : Stack) {T : Finset Cell} {d : ℕ} {q : Wire → ℝ} {A B : ℝ}
    (h : Quiet σ T d A q) (le : A ≤ B) : Quiet σ T d B q :=
  fun i => (h i).trans le

theorem Quiet.add (σ : Stack) {T : Finset Cell} {d : ℕ} {q v : Wire → ℝ} {A B : ℝ}
    (h : Quiet σ T d A q) (g : Quiet σ T d B v) : Quiet σ T d (A+B) (q+v) := by
  intro i
  have eq (x : Cell) : osc σ i (q+v) x = osc σ i q x + osc σ i v x := by
    unfold osc
    split <;> simp
  refine le_trans ?_ (add_le_add (h i) (g i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [eq,sum_add_distrib,add_div]
  exact abs_add_le _ _

end DiamondDimerizationEntropy.GridIce
