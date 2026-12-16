module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairSignedMean.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairSign
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail Finset

variable (σ : Stack) (D : Finset Cell)

private theorem inside_count :
    ((darts σ D).filter (fun x => endAt σ x.2 x.1 ∈ nodes D)).card = 8*D.card := by
  have eq : ((darts σ D).filter (fun x => endAt σ x.2 x.1 ∈ nodes D)).card =
      (nodes D ×ˢ (univ : Finset (Fin 4))).card := by
    refine card_bij' (fun x _ => (endAt σ x.2 x.1,x.1.2))
      (fun p _ => (socket σ p.1 p.2,p.1.2)) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    · intro p hp
      have h := (mem_product.mp hp).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨socket_mem σ D h _,mem_univ _⟩,
        by rw [end_socket]; exact h⟩
    · intro x _; simp
    · intro p _; simp
  rw [eq,nodes,card_product,card_product]
  simp only [card_univ,Fintype.card_bool,Fintype.card_fin]
  omega

theorem signed_avg {z : Pair} (g : Good σ D z) (n : ℕ) (hn : 0 < n) :
    |(∑ x ∈ darts σ D, sign z x * avg (turn σ D (g.routing σ D)) (rise z.level) n x) -
      ∑ x ∈ darts σ D, sign z x * rise z.level x| ≤
      2*n*((darts σ D).card - 8*(D.card:ℝ)) := by
  classical
  let T := turn σ D (g.routing σ D)
  let S := darts σ D
  let P := fun x : Dart => endAt σ x.2 x.1 ∈ nodes D
  let B := S.filter (fun x => ¬ P x)
  have count : (B.card:ℝ) = S.card - 8*(D.card:ℝ) := by
    have eq := card_filter_add_card_filter_not (s := S) P
    change (S.filter P).card + B.card = S.card at eq
    rw [show (S.filter P).card = 8*D.card from inside_count σ D] at eq
    rw [← eq]
    push_cast
    ring
  have perm : S.image T = S := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injOn T.injective.injOn).ge
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact darts_preserve σ D _ x hx
  let F := fun j : ℕ => ∑ x ∈ S, sign z x * rise z.level ((T^j) x)
  have active (j : ℕ) (x : Dart) : z.level ((T^j) x).1 = 1 ↔ z.level x.1 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (turn_active σ D (g.routing σ D) _).trans ih
  have step (j : ℕ) : |F (j+1)-F j| ≤ 2*B.card := by
    have eq : F j = ∑ x ∈ S, sign z (T x) * rise z.level ((T^j) (T x)) := by
      unfold F
      conv_lhs => rw [← perm,sum_image T.injective.injOn]
    rw [eq]
    simp only [F,pow_succ,Equiv.Perm.mul_apply,← sum_sub_distrib,← sub_mul]
    have fe : S.filter (fun x => ¬ P x) = B := rfl
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun x => if ¬ P x then (2:ℝ) else 0) fun x _ => ?_).trans_eq ?_)
    · by_cases px : P x
      · by_cases lit : z.level x.1 = 1
        · simp [px,T,sign_step σ D g x lit px]
        have off : z.level ((T^j) (T x)).1 ≠ 1 := by
          simpa only [pow_succ,Equiv.Perm.mul_apply] using (active (j+1) x).not.mpr lit
        simp [rise,off,px]
      · rw [ite_eq_left px,abs_mul]
        have bs (y : Dart) : |sign z y| = 1 := by unfold sign; split <;> simp
        refine (mul_le_of_le_one_right (abs_nonneg _) (rise_bound _ _)).trans ?_
        exact (abs_sub _ _).trans (by rw [bs,bs]; norm_num)
    · rw [← sum_filter,fe,sum_const,nsmul_eq_mul,mul_comm]
  have bound (j : ℕ) : |F j-F 0| ≤ 2*j*B.card := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (abs_sub_le _ (F j) _).trans ((add_le_add (step j) ih).trans_eq ?_)
      rw [Nat.cast_succ]
      ring
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have eq : (∑ x ∈ S, sign z x * avg T (rise z.level) n x) - F 0 =
      (∑ j ∈ range n, (F j - F 0)) / n := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hp.ne']
    simp only [avg,← mul_div_assoc,mul_sum]
    simp only [div_eq_mul_inv,← sum_mul,F]
    rw [sum_comm]
  change |(∑ x ∈ S, sign z x * avg T (rise z.level) n x) - F 0| ≤ 2*n*(S.card - 8*(D.card:ℝ))
  rw [eq,← count,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => 2*(n:ℝ)*B.card) fun j hj => (bound j).trans ?_).trans_eq ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_range.mp hj).le) (by norm_num)) (Nat.cast_nonneg _)
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

end DiamondDimerizationEntropy.PairGraph
