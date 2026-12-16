module

public import DiamondDimerizationEntropy.PrismWrap
public import DiamondDimerizationEntropy.PrismScore
@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Blocks OpenRouting
open PairGraph (domain Tilt)
noncomputable section
variable {H W P u v : ℕ} {c η δ : ℝ} {σ : ℕ → Bool} {A : Rows} {χ : Raw → ℝ}

variable {R T d b k : ℕ} {p : Raw} {C r : ℝ}

theorem deep_weaken (h : u ≤ v) (w : Deep W v p) : Deep W u p := by
  unfold Deep at *; omega

theorem tile_deep (σ : ℕ → Bool) (i : Index T R) (x y : Tile d)
    (h : Deep W (b+2*d) (pos σ i x)) : Deep W b (pos σ i y) := by
  have a := limits x
  have z := limits y
  cases e : σ (i.1.val*width d) <;>
    simp only [Deep,pos,e,sign,ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul,
      abs_le] at a z h ⊢ <;> omega

theorem tile_top (i : Index T R) (x y : Tile d) (h : level i x + (b+2*d) < W) :
    level i y + b < W := by
  have a := abs_le.mp (limits x).2.2
  have z := abs_le.mp (limits y).2.2
  have g := level_eq i x
  have f := level_eq i y
  omega

theorem cover_tile (σ : ℕ → Bool) (hk : k < T*width d) (hp : p ∈ square (R*width d)) :
    ∃ i : Index T R, ∃ x : Tile d, level i x = k ∧ pos σ i x = p := by
  have e : (k,p) ∈ box (T*width d) (R*width d) := mem_product.mpr ⟨mem_range.mpr hk,hp⟩
  rw [← image_place σ] at e
  obtain ⟨⟨i,x⟩,_,t⟩ := mem_image.mp e
  exact ⟨i,x,congrArg Prod.fst t,congrArg Prod.snd t⟩

def ends (W b : ℕ) : Finset ℤ := Ico 0 b ∪ Ico ((W:ℤ)-b) W

def border (W b : ℕ) : Finset Raw :=
  ends W b ×ˢ Ico 0 (W:ℤ) ∪ Ico 0 (W:ℤ) ×ˢ ends W b

theorem ends_card (W b : ℕ) : (ends W b).card ≤ 2*b := by
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Ico,Int.card_Ico]
  omega

theorem border_card (W b : ℕ) : (border W b).card ≤ 4*b*W := by
  refine (card_union_le _ _).trans ?_
  simp only [card_product,Int.card_Ico,sub_zero,Int.toNat_natCast]
  nlinarith [Nat.mul_le_mul_right W (ends_card W b)]

theorem border_cover (hp : p ∈ square W) (h : ¬Deep W b p) : p ∈ border W b := by
  simp only [Deep,mem_square] at hp h
  simp only [border,ends,mem_union,mem_product,mem_Ico]
  omega

theorem sum_except {ι : Type} [DecidableEq ι] (s t : Finset ι) {f g : ι → ℝ}
    (hC : 0 ≤ C) (inside : ∀ i ∈ s, i ∉ t → f i ≤ g i + r)
    (outside : ∀ i ∈ s, f i ≤ g i + r + C) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i + s.card*r + t.card*C := by
  have a : ∑ i ∈ s, f i ≤ ∑ i ∈ s, (g i+r+if i ∈ t then C else 0) := by
    apply sum_le_sum
    intro i hi
    split
    · exact outside i hi
    rw [add_zero]
    exact inside i hi ‹_›
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter] at a
  exact a.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (show s.filter (· ∈ t) ⊆ t from
      fun _ h => (mem_filter.mp h).2)) hC) _)

theorem sum_deep {f g : Raw → ℝ} (hC : 0 ≤ C)
    (inside : ∀ p ∈ square W, Deep W b p → f p ≤ g p + r)
    (outside : ∀ p ∈ square W, f p ≤ g p + r + C) :
    ∑ p ∈ square W, f p ≤ ∑ p ∈ square W, g p + W*(W:ℝ)*r + 4*b*W*C := by
  have a := sum_except (square W) (border W b) hC
    (fun p hp h => inside p hp (by by_contra e; exact h (border_cover hp e))) outside
  rw [card_square,Nat.cast_mul] at a
  exact a.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast border_card W b) hC) _)

theorem cost_deep {f g : ℕ → Raw → ℝ} (hC : 0 ≤ C)
    (inside : ∀ k < H, ∀ p ∈ square W, Deep W b p → f k p ≤ g k p)
    (outside : ∀ k < H, ∀ p ∈ square W, f k p ≤ g k p + C) :
    total H W f ≤ total H W g + H*(4*b*W*C) := by
  have a (k) (hk : k ∈ range H) :
      ∑ p ∈ square W, f k p ≤ ∑ p ∈ square W, g k p + 4*b*W*C := by
    simpa only [mul_zero,add_zero] using sum_deep (r:=0) (f:=f k) (g:=g k) (b:=b) hC
      (fun p hp h => by rw [add_zero]; exact inside k (mem_range.mp hk) p hp h)
      (fun p hp => by rw [add_zero]; exact outside k (mem_range.mp hk) p hp)
  simpa only [total,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] using sum_le_sum a

end
end DiamondDimerizationEntropy.Prism
