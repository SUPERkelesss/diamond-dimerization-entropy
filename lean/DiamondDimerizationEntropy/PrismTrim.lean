module

public import DiamondDimerizationEntropy.Overlay
public import DiamondDimerizationEntropy.PrismCut
/-! Finite lateral clipping on a free square. Adapted from the Grid,
PrismTaper, PrismCut and PrismCollar estimates of ice-residual-entropy. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Blocks
open PairGraph (domain Tilt)
noncomputable section
variable {H W P u v : ℕ} {c η δ : ℝ} {σ : ℕ → Bool} {A : Rows} {χ : Raw → ℝ}

structure Trim (W u v : ℕ) (c η : ℝ) (χ : Raw → ℝ) : Prop where
  unit : ∀ p, 0 ≤ χ p ∧ χ p ≤ c
  near : ∀ p q, Adj p q → |χ p - χ q| ≤ η
  full : ∀ p, Deep W v p → ∀ q, Adj p q → χ q = c
  zero : ∀ p, ¬Deep W u p → ∀ q, Adj p q → χ q = 0

theorem trim_exists (W : ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hη : 0 < η)
    (h : ((v:ℝ) - u - 2)*η ≥ 1) : ∃ χ, Trim W u v c η χ := by
  refine ⟨fun p => c * ramp η (margin W p - u),?_,?_,?_,?_⟩
  · intro p
    exact ⟨mul_nonneg hc (le_max_left _ _),
      mul_le_of_le_one_right hc (max_le zero_le_one (min_le_left _ _))⟩
  · intro p q e
    rw [← mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg hc).trans_le hc')).trans
      (ramp_near hη ?_)
    rw [sub_sub_sub_cancel_right]
    exact near_margin e W
  · intro p hp q e
    have f : (v:ℤ) - u - 2 ≤ margin W q - u := by
      simp only [Deep,Adj,abs_le] at hp e
      unfold margin
      omega
    have g : (1:ℝ) ≤ ((margin W q - (u:ℤ):ℤ):ℝ)*η :=
      h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast f) hη.le)
    rw [ramp,min_eq_left g,max_eq_right zero_le_one,mul_one]
  intro p hp q e
  have f : margin W q - u ≤ 0 := by
    simp only [Deep,Adj,abs_le] at hp e
    unfold margin
    omega
  have g : ((margin W q - (u:ℤ):ℤ):ℝ)*η ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast f) hη.le
  rw [ramp,max_eq_left ((min_le_right _ _).trans g),mul_zero]

theorem adjust_step {k : ℕ} (hk : k < H) (p : Raw) :
    adjust σ H A χ k p = incomingChange σ A χ k p 1 +
      incomingChange σ A χ k p 2 + adjust σ H A χ (k+1) p := by
  have e : Ico k H = insert k (Ico (k+1) H) := by ext; simp; omega
  rw [adjust,adjust,e,sum_insert (by simp)]

theorem trim_sum (a : Valid σ H W A) {k p} (hk : k < H) (hp : p ∈ square W)
    (b : Bool) : (∑ j, cut σ H A χ k p b j) = 1 := by
  have e := (a.ok k hk p hp b).2
  rw [Fin.sum_univ_four] at e ⊢
  cases b
  · simp [cut,shrink]
    linear_combination χ p * e
  simp [cut,shrink]
  rw [adjust_step hk]
  simp [incomingChange]
  linear_combination χ p * e

theorem adjust_le (a : Valid σ H W A) (t : Trim W u v c η χ) (he : 0 ≤ η)
    (k : ℕ) {p} (hp : p ∈ square W) :
    |adjust σ H A χ k p| ≤ 2*H*η := by
  have z (i) (hi : i ∈ Ico k H) (j : Fin 3) : |incomingChange σ A χ i p j| ≤ η := by
    rw [incomingChange,abs_mul]
    have b := (a.ok _ (mem_Ico.mp hi).2 _ hp true).1 j.castSucc
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
      ⟨by linarith,by linarith⟩)).trans (t.near _ _ (adj_prev _ _ _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => η+η) fun i hi =>
    (abs_add_le _ _).trans (add_le_add (z i hi 1) (z i hi 2))).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have b : ((H-k:ℕ):ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
  linarith only [mul_le_mul_of_nonneg_right b he]

theorem cut_valid (a : Valid σ H W A) (t : Trim W u v c η χ) (he : 0 ≤ η)
    (hδ : 2*H*η ≤ δ)
    (slack : ∀ k < H, ∀ p ∈ square W, ∀ b i, ∀ w : ℝ, 0 ≤ w → w ≤ c →
      δ ≤ shrink w (A k p b i) ∧ shrink w (A k p b i) ≤ 1-δ) :
    Valid σ H W (cut σ H A χ) := by
  constructor
  · intro k hk p hp b
    refine ⟨fun j => ?_,trim_sum a hk hp b⟩
    have bd (q : Raw) (i : Fin 4) (e : ℝ) (bar : |e| ≤ 2*H*η) :
        0 ≤ shrink (χ q) (A k p b i) + e ∧ shrink (χ q) (A k p b i) + e ≤ 1 := by
      have l := slack k hk p hp b i _ (t.unit q).1 (t.unit q).2
      constructor <;> linarith only [l,abs_le.mp bar,hδ]
    have mid (q : Raw) (i : Fin 4) : 0 ≤ shrink (χ q) (A k p b i) ∧
        shrink (χ q) (A k p b i) ≤ 1 := by
      simpa using bd q i 0 (by rw [abs_zero]; positivity)
    fin_cases j
    · simpa [cut,sub_eq_add_neg] using bd p 0 (-adjust σ H A χ (k+1) p)
        (by rw [abs_neg]; exact adjust_le a t he _ hp)
    · cases b <;> simp [cut] <;> apply mid
    · cases b <;> simp [cut] <;> apply mid
    · exact bd p 3 _ (adjust_le a t he _ hp)
  · intro k hk p hp j hq
    have h := a.hor k hk p hp j hq
    fin_cases j <;> simp [cut,hop] at h ⊢ <;> rw [h]
  intro k hk p hp
  simp [cut,a.ver k hk p hp]

theorem cut_off (t : Trim W u v c η χ) {p} (hp : ¬Deep W u p) (k b j) :
    cut σ H A χ k p b j = 1/4 := by
  rw [cut_const (t.zero _ hp)]
  simp [shrink]

theorem cut_on (t : Trim W u v c η χ) {p} (hp : Deep W v p) (k b j) :
    cut σ H A χ k p b j = shrink c (A k p b j) := cut_const (t.full _ hp) _ _ _

end
end DiamondDimerizationEntropy.Prism
