module

public import DiamondDimerizationEntropy.PrismFees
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

theorem Credit.central {i : Index T R} (hq : 0 < q) (hq' : q ≤ 1)
    (h : ∀ (x : Tile d) b j, A (level i x) (pos σ i x) b j = 1/4) :
    Credit σ i d A (bulkP 0 - q*bulkP 0) := by
  right
  refine ⟨_,center_mem,q,1/4,hq,hq',fun j => by norm_num,?_,?_⟩
  · intro x b j
    rw [h,sub_self,abs_zero]
    positivity
  rw [PairGraph.entropy_center]; exact le_of_eq (by ring)

theorem Credit.move {i : Index R R} {j : Index T R} {c : ℝ}
    (hc : Credit σ j d A c)
    (he : ∀ x : Tile d, U (level i x) (pos σ i x) = A (level j x) (pos σ j x)) :
    Credit σ i d U c := by
  rcases hc with h|⟨a,ha,r,v,t,w,k,l,y⟩
  · exact Or.inl h
  right
  refine ⟨a,ha,r,v,t,w,k,fun x => ?_,y⟩
  rw [he]
  exact l x

theorem Earns.extend (a : Earns σ T R d A f) (hq : 0 < q) (hq' : q ≤ 1)
    (cp : ∀ k < T*width d, ∀ p ∈ square (R*width d), Deep (R*width d) v p → U k p = A k p)
    (rest : ∀ k ≥ T*width d, k+z < R*width d →
      ∀ p ∈ square (R*width d), Deep (R*width d) z p → ∀ b j, U k p b j = 1/4) :
    Earns σ R R d U (adjustFee (R*width d) (T*width d) (v+2*d) (z+2*d) q f) := by
  intro i x
  rw [adjustFee]
  by_cases h : level i x < T*width d
  · rw [ite_eq_left h]
    split
    · rename_i hp
      have t : i.1.val < T := by
        by_contra! e
        exact h.not_ge ((Nat.mul_le_mul_right (width d) e).trans (level_bounds i x).1)
      let j : Index T R := (⟨i.1.val,t⟩,i.2)
      exact (a j x).move fun y => cp (level j y) (level_lt j y) _
        (pos_mem σ i y) (tile_deep σ i x y hp)
    exact Or.inl (by simp)
  rw [ite_eq_right h]
  split
  · rename_i hp
    refine Credit.central hq hq' fun y => rest _ ?_ (tile_top i x y hp.1)
      _ (pos_mem σ i y) (tile_deep σ i x y hp.2)
    have j : T ≤ i.1.val := by
      by_contra! e
      exact h ((level_bounds i x).2.trans_le (Nat.mul_le_mul_right _ (show i.1.val+1 ≤ T from e)))
    exact (Nat.mul_le_mul_right _ j).trans (level_bounds i y).1
  exact Or.inl (by simp)

theorem Trial.valid (a : Trial σ H P A) (W : ℕ) : Valid σ H W A :=
  ⟨fun _ _ _ _ => a.ok _ _,fun k _ p _ j _ => a.hor k p j,fun k _ p _ => a.ver k p⟩

theorem Trial.cut_top (a : Trial σ H P A) (hk : H ≤ k) (p b j) :
    cut σ H A χ k p b j = 1/4 := by
  have e (i) (hi : H ≤ i) : adjust σ H A χ i p = 0 := by
    rw [adjust,Ico_eq_empty_of_le hi,sum_empty]
  cases b <;> fin_cases j <;>
    simp [cut,a.end_eq k hk,e k hk,e (k+1) (by omega),shrink]

theorem Trial.cut_valid_large (a : Trial σ H P A) (t : Trim W u v 1 η χ) (he : 0 ≤ η)
    (hδ : 2*H*η ≤ δ) (small : δ ≤ 1/4)
    (gap : ∀ k p b j, |A k p b j-1/2| ≤ 1/2-δ) : Valid σ W W (cut σ H A χ) := by
  have b : Valid σ H W (cut σ H A χ) := by
    apply cut_valid (a.valid W) t he hδ
    intro k hk p hp b j w hw hw'
    have z := abs_le.mp (gap k p b j)
    unfold shrink
    constructor <;> nlinarith
  constructor
  · intro k hk p hp s
    by_cases h : k < H
    · exact b.ok k h p hp s
    rw [show cut σ H A χ k p s = fun _ => 1/4 from funext (a.cut_top (le_of_not_gt h) p s)]
    exact center_mem
  · intro k hk p hp j hq
    by_cases h : k < H
    · exact b.hor k h p hp j hq
    rw [a.cut_top (le_of_not_gt h),a.cut_top (le_of_not_gt h)]
  intro k hk p hp
  simp [cut,a.ver k p]

end
end DiamondDimerizationEntropy.Prism
