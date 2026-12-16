module

public import DiamondDimerizationEntropy.PrismClipUpper
@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Blocks OpenRouting
open PairGraph (domain Tilt)
noncomputable section
variable {H W P u v : ℕ} {c η δ : ℝ} {σ : ℕ → Bool} {A : Rows} {χ : Raw → ℝ}

variable {R T d b k : ℕ} {p : Raw} {C r : ℝ}

open PairGraph (bulkP entropy)
open scoped BigOperators
variable {U : Rows} {B F : ℕ → Raw → Tilt} {g : Raw → ℝ} {G : ℝ}

variable {f : ℕ → Raw → ℝ} {z : ℕ} {q : ℝ}

theorem Earns.nonneg (h : Earns σ T R d A f) (hk : k < T*width d)
    (hp : p ∈ square (R*width d)) : 0 ≤ f k p := by
  obtain ⟨i,x,rfl,rfl⟩ := cover_tile σ hk hp
  rcases h i x with l|⟨a,ha,q,_,hq,_,_,_,l⟩
  · linarith only [bulk_nonneg,l]
  linarith only [l,PairGraph.entropy_max ha,mul_nonneg hq.le (PairGraph.entropy_nonneg ha)]

open scoped Classical in
def adjustFee (W H b z : ℕ) (q : ℝ) (f : ℕ → Raw → ℝ) (k : ℕ) (p : Raw) :=
  if k < H then (if Deep W b p then f k p else bulkP 0)
  else (if k+z < W ∧ Deep W z p then q*bulkP 0 else bulkP 0)

theorem late_cost (b : ℕ) (f : ℕ → Raw → ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∑ k ∈ Ico H W, ∑ p ∈ square W, adjustFee W H b z q f k p ≤
      W*(W:ℝ)*W*(q*bulkP 0) + 5*z*W*W*bulkP 0 := by
  let M := bulkP 0
  let Y := W*(W:ℝ)*(q*M) + 4*z*W*M
  have m : 0 ≤ M := bulk_nonneg
  have y : 0 ≤ Y := by unfold Y; positivity
  have a : ∑ k ∈ Ico H W, ∑ p ∈ square W, adjustFee W H b z q f k p ≤
      ∑ _k ∈ Ico H W, (0:ℝ) + (Ico H W).card*Y + (Ico (W-z) W).card*(W*(W:ℝ)*M) := by
    apply sum_except (Ico H W) (Ico (W-z) W) (by positivity)
    · intro k hk no
      rw [zero_add]
      simp only [mem_Ico] at hk no
      have e := sum_deep (W:=W) (b:=z) (f:=adjustFee W H b z q f k)
        (g:=fun _ => 0) (r:=q*M) m (by
          intro p hp h
          rw [adjustFee,ite_eq_right (by omega),ite_eq_left ⟨by omega,h⟩,zero_add])
        (by
          intro p hp
          rw [zero_add,adjustFee,ite_eq_right (by omega)]
          split
          · exact le_add_of_nonneg_right m
          exact le_add_of_nonneg_left (mul_nonneg hq m))
      simpa only [sum_const_zero,zero_add] using e
    intro k hk
    refine le_trans ?_ (le_add_of_nonneg_left (by rwa [zero_add]))
    have e : ∑ p ∈ square W, adjustFee W H b z q f k p ≤ ∑ _p ∈ square W, M := by
      apply sum_le_sum
      intro p _
      rw [adjustFee,ite_eq_right (not_lt.mpr (mem_Ico.mp hk).1)]
      split
      · exact mul_le_of_le_one_left m hq'
      exact le_rfl
    simpa only [sum_const,card_square,nsmul_eq_mul,Nat.cast_mul] using e
  have c1 : ((Ico H W).card:ℝ) ≤ W := by
    exact_mod_cast (by rw [Nat.card_Ico]; omega : (Ico H W).card ≤ W)
  have c2 : ((Ico (W-z) W).card:ℝ) ≤ z := by
    exact_mod_cast (by rw [Nat.card_Ico]; omega : (Ico (W-z) W).card ≤ z)
  simp only [sum_const_zero,zero_add] at a
  refine a.trans ((add_le_add (mul_le_mul_of_nonneg_right c1 y)
    (mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ W*(W:ℝ)*M))).trans ?_)
  unfold Y M; exact le_of_eq (by ring)

theorem fee_total (h : H ≤ W) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hf : ∀ k < H, ∀ p ∈ square W, 0 ≤ f k p) (b z : ℕ) :
    total W W (adjustFee W H b z q f) ≤ total H W f + H*(4*b*W*bulkP 0)
      + (W*(W:ℝ)*W*(q*bulkP 0) + 5*z*W*W*bulkP 0) := by
  rw [total,← sum_range_add_sum_Ico _ h]
  refine add_le_add ?_ (late_cost b f hq hq')
  refine cost_deep (b:=b) bulk_nonneg ?_ ?_
  · intro k hk p hp t
    rw [adjustFee,ite_eq_left hk,ite_eq_left t]
  intro k hk p hp
  rw [adjustFee,ite_eq_left hk]
  split
  · exact le_add_of_nonneg_right bulk_nonneg
  exact le_add_of_nonneg_left (hf k hk p hp)

end
end DiamondDimerizationEntropy.Prism
