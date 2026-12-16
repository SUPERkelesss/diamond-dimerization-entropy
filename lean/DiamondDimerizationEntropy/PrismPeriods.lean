module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismPeriods.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismMean

/-! Repetition of a raw period inside a square. The full periods in the
interior have an exact product parametrization, also at tile scale. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset OpenRouting
open scoped BigOperators
noncomputable section

def move (P : ℕ) (v p : Raw) : Raw := (p.1 + v.1*P,p.2 + v.2*P)

def Cycle {E : Type*} (P : ℕ) (f : Raw → E) := ∀ v p, f (move P v p) = f p

def band (D r : ℕ) : Finset Raw :=
  Ico (D:ℤ) (D+(r:ℤ)) ×ˢ Ico (D:ℤ) (D+(r:ℤ))

def core (P D r : ℕ) := (band D r ×ˢ square P).image fun z => move P z.1 z.2

abbrev span (D r : ℕ) := D+r+D

theorem mem_band {D r : ℕ} {v : Raw} : v ∈ band D r ↔
    ((D:ℤ) ≤ v.1 ∧ v.1 < D+(r:ℤ)) ∧ ((D:ℤ) ≤ v.2 ∧ v.2 < D+(r:ℤ)) := by simp [band]

@[simp] theorem card_band (D r : ℕ) : (band D r).card = r*r := by
  simp [band,Int.card_Ico]

theorem band_ne (D : ℕ) {r : ℕ} (hr : 0 < r) : (band D r).Nonempty := by
  rw [← card_pos,card_band]; exact Nat.mul_pos hr hr

theorem move_add (P : ℕ) (v p a : Raw) : move P v (p+a) = move P v p + a := by
  ext <;> simp [move] <;> ring

theorem move_comp (P : ℕ) (w v p : Raw) : move P w (move P v p) = move P (w+v) p := by
  ext <;> simp [move] <;> ring

variable {D r R d P : ℕ}

theorem mem_core {p : Raw} : p ∈ core P D r ↔
    ∃ v ∈ band D r, ∃ x ∈ square P, move P v x = p := by
  constructor
  · intro h
    obtain ⟨⟨v,x⟩,m,e⟩ := mem_image.mp h
    exact ⟨v,(mem_product.mp m).1,x,(mem_product.mp m).2,e⟩
  rintro ⟨v,hv,x,hx,e⟩
  exact mem_image.mpr ⟨(v,x),mem_product.mpr ⟨hv,hx⟩,e⟩

private theorem sep {a b x y : ℤ} (hx : 0 ≤ x ∧ x < P) (hy : 0 ≤ y ∧ y < P)
    (e : x+a*P = y+b*P) : a = b ∧ x = y := by
  rcases lt_trichotomy a b with h|h|h
  · have := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) (Int.natCast_nonneg P)
    rw [add_mul,one_mul] at this
    omega
  · subst b; exact ⟨rfl,add_right_cancel e⟩
  · have := mul_le_mul_of_nonneg_right (show b+1 ≤ a by omega) (Int.natCast_nonneg P)
    rw [add_mul,one_mul] at this
    omega

theorem move_inj : Set.InjOn (fun z : Raw × Raw => move P z.1 z.2)
    (band D r ×ˢ square P : Finset (Raw × Raw)) := by
  rintro ⟨v,p⟩ hp ⟨w,q⟩ hq e
  obtain ⟨a,b⟩ := mem_square.mp (mem_product.mp hp).2
  obtain ⟨c,d'⟩ := mem_square.mp (mem_product.mp hq).2
  simp only [move,Prod.mk.injEq] at e
  obtain ⟨e₁,e₂⟩ := sep a c e.1
  obtain ⟨e₃,e₄⟩ := sep b d' e.2
  exact Prod.ext (Prod.ext e₁ e₃) (Prod.ext e₂ e₄)

theorem core_sum (P D r : ℕ) (f : Raw → ℝ) :
    ∑ p ∈ core P D r, f p = ∑ v ∈ band D r, ∑ p ∈ square P, f (move P v p) := by
  rw [core,sum_image move_inj,sum_product]

@[simp] theorem card_core (P D r : ℕ) : (core P D r).card = r*r*(P*P) := by
  rw [core,card_image_of_injOn move_inj,card_product,card_band,card_square]

theorem core_bounds {p : Raw} (hp : p ∈ core P D r) :
    ((↑(D*P):ℤ) ≤ p.1 ∧ p.1 < ↑((D+r)*P)) ∧
    ((↑(D*P):ℤ) ≤ p.2 ∧ p.2 < ↑((D+r)*P)) := by
  obtain ⟨v,hv,x,hx,rfl⟩ := mem_core.mp hp
  have aux (a b : ℤ) (ha : (D:ℤ) ≤ a ∧ a < D+(r:ℤ)) (hb : 0 ≤ b ∧ b < P) :
      (↑(D*P):ℤ) ≤ b+a*P ∧ b+a*P < ↑((D+r)*P) := by
    push_cast
    have := mul_le_mul_of_nonneg_right ha.1 (Int.natCast_nonneg P)
    have t := mul_le_mul_of_nonneg_right (show a+1 ≤ D+(r:ℤ) by omega) (Int.natCast_nonneg P)
    rw [add_mul,one_mul] at t
    omega
  exact ⟨aux _ _ (mem_band.mp hv).1 (mem_square.mp hx).1,
    aux _ _ (mem_band.mp hv).2 (mem_square.mp hx).2⟩

theorem core_sub (P D r : ℕ) : core P D r ⊆ square (span D r*P) := by
  intro p hp
  have := core_bounds hp
  rw [mem_square,span,Nat.add_mul]
  omega

theorem full (P r : ℕ) : core P 0 r = square (r*P) := by
  refine eq_of_subset_of_card_le (by simpa [span] using core_sub P 0 r) ?_
  rw [card_square,card_core]
  exact le_of_eq (by ring)

theorem Cycle.sum {f : Raw → ℝ} (h : Cycle P f) (D r : ℕ) :
    ∑ p ∈ core P D r, f p = (r:ℝ)*r*(∑ p ∈ square P, f p) := by
  simp only [core_sum,h _ _,sum_const,nsmul_eq_mul,card_band,Nat.cast_mul]

theorem Cycle.full_sum {f : Raw → ℝ} (h : Cycle P f) (r : ℕ) :
    ∑ p ∈ square (r*P), f p = (r:ℝ)*r*(∑ p ∈ square P, f p) := by
  rw [← full,h.sum]

theorem repeat_tile {T : ℕ} (σ : ℕ → Bool) (i : Index T R) {v : Raw} (hv : v ∈ band D r) :
    ∃ j : Index T (span D r * R), ∀ x : Tile d,
      level j x = level i x ∧ pos σ j x = move (R*width d) v (pos σ i x) := by
  have aux (k : Fin R) {a : ℤ} (h : (D:ℤ) ≤ a ∧ a < D+(r:ℤ)) :
      k.val+a.toNat*R < span D r * R := by
    have m := Nat.mul_le_mul_right R (show a.toNat+1 ≤ span D r by unfold span; omega)
    rw [Nat.succ_mul] at m
    omega
  obtain ⟨a,b⟩ := mem_band.mp hv
  refine ⟨(i.1,⟨_,aux i.2.1 a⟩,⟨_,aux i.2.2 b⟩),fun x => ⟨rfl,?_⟩⟩
  ext <;> simp [pos,move,base,Int.toNat_of_nonneg (by omega : 0 ≤ v.1),
    Int.toNat_of_nonneg (by omega : 0 ≤ v.2)] <;> ring

end
end DiamondDimerizationEntropy.Prism
