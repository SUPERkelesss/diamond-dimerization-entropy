module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismMean.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismRate
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Jensen's inequality for the charge in normalized lattice averages.
The proof uses affine upper tests for entropy, also at saturated means. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Grid3 OpenRouting Finset
open PairGraph (Tilt domain entropy entropy_le entropy_nonneg entropy_max le_entropy work
  bulkP vol vol_pos)
open scoped BigOperators
noncomputable section

variable {ι : Type} {s : Finset ι} {a : ι → Tilt} {d T R H W : ℕ} {σ : ℕ → Bool}
  {A : Rows} {B : ℕ → Raw → Tilt}

theorem mean_mem (hs : s.Nonempty) (h : ∀ i ∈ s, a i ∈ domain) :
    (𝔼 i ∈ s, a i) ∈ domain := by
  constructor
  · intro j
    rw [expect_apply]
    exact ⟨expect_nonneg fun i hi => ((h i hi).1 j).1,expect_le hs fun i hi =>
      ((h i hi).1 j).2⟩
  simp only [expect_apply,← expect_sum_comm]
  exact (expect_congr rfl fun i hi => (h i hi).2).trans (expect_const hs _)

theorem jensen (hs : s.Nonempty) (h : ∀ i ∈ s, a i ∈ domain) :
    charge (𝔼 i ∈ s, a i) ≤ 𝔼 i ∈ s, charge (a i) := by
  rw [charge,show (𝔼 i ∈ s, charge (a i)) = bulkP 0 - 𝔼 i ∈ s, entropy (a i) by
    simp only [charge,expect_sub_distrib,expect_const hs]]
  apply sub_le_sub_left
  apply le_entropy
  intro L
  have p := expect_le_expect (fun i hi => entropy_le (h i hi) L)
  simp only [expect_sub_distrib,expect_const hs,work,expect_sum_comm,expect_apply,
    mul_expect] at p ⊢
  exact p

theorem charge_bounds {a : Tilt} (h : a ∈ domain) :
    0 ≤ charge a ∧ charge a ≤ bulkP 0 :=
  ⟨sub_nonneg.mpr (entropy_max h),sub_le_self _ (entropy_nonneg h)⟩

theorem center_mem : (fun _ => 1/4) ∈ domain :=
  ⟨fun _ => by norm_num,by norm_num⟩

theorem bulk_nonneg : 0 ≤ bulkP 0 :=
  (entropy_nonneg center_mem).trans (entropy_max center_mem)

theorem tile_ne (d : ℕ) : (univ : Finset (Tile d)).Nonempty := by
  rw [← card_pos,card_univ,Fintype.card_coe,card_cube]
  positivity

theorem Averaged.mean (avg : Averaged σ T R d A B) (i : Index T R) (x : Tile d) :
    B (level i x) (pos σ i x) =
      𝔼 y : Tile d, A (level i y) (pos σ i y) false := by
  rw [avg i x]
  funext j
  simp only [expect_apply,expect_eq_sum_div_card,card_univ,Fintype.card_coe,vol]

theorem Averaged.mem (avg : Averaged σ T R d A B)
    (ok : Valid σ (T*width d) (R*width d) A)
    {k : ℕ} (hk : k < T*width d) {p : Raw} (hp : p ∈ square (R*width d)) :
    B k p ∈ domain := by
  have m : (k,p) ∈ box (T*width d) (R*width d) := mem_product.mpr ⟨mem_range.mpr hk,hp⟩
  rw [← image_place σ] at m
  obtain ⟨⟨i,x⟩,_,e⟩ := mem_image.mp m
  simp only [place,Prod.mk.injEq] at e
  rw [← e.1,← e.2,avg.mean i x]
  exact mean_mem (tile_ne d) fun y _ => ok.ok _ (level_lt i y) _ (pos_mem σ i y) _

theorem bottom_bound (ok : Valid σ H W A) (hh : 0 < H) {p : Raw} (hp : p ∈ square W) :
    |bottom A p| ≤ 1 := by
  have h := (ok.ok 0 hh _ hp true).1 3
  rw [bottom,abs_le]
  constructor <;> linarith

theorem square_ne (hp : 0 < W) : (square W).Nonempty := by
  rw [← card_pos,card_square]
  exact Nat.mul_pos hp hp

end
end DiamondDimerizationEntropy.Prism
