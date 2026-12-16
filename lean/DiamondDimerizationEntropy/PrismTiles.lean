module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismTiles.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenLargeDeviation


/-! Raw coordinates on the open rectangular test prism. Reflect both
horizontal coordinates in a negative block. The order of the four
bond labels in a tile is always the diamond order. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Grid3 OpenRouting Finset
noncomputable section

abbrev Raw := ℤ × ℤ
abbrev Index (T R : ℕ) := Fin T × Fin R × Fin R
abbrev width (d : ℕ) := 2*d+1

def square (W : ℕ) : Finset Raw := Ico 0 (W:ℤ) ×ˢ Ico 0 (W:ℤ)
def box (H W : ℕ) := range H ×ˢ square W

theorem mem_square {W : ℕ} {p : Raw} : p ∈ square W ↔
    (0 ≤ p.1 ∧ p.1 < W) ∧ (0 ≤ p.2 ∧ p.2 < W) := by simp [square]

@[simp] theorem card_square (W : ℕ) : (square W).card = W * W := by
  simp [square,Int.card_Ico]

@[simp] theorem card_box (H W : ℕ) : (box H W).card = H * (W * W) := by simp [box]

def sign (s : Bool) : ℤ := if s then 1 else -1

def hop (s : Bool) (j : Fin 3) : Raw :=
  if j = 0 then 0 else if j = 1 then (sign s,0) else (0,sign s)

def Regular (σ : ℕ → Bool) (d : ℕ) :=
  ∀ i k : ℕ, i * width d ≤ k → k < (i+1) * width d → σ k = σ (i * width d)

variable {T R d : ℕ} (σ : ℕ → Bool)

def base (i : ℕ) (d : ℕ) : ℤ := (↑(i * width d) : ℤ) + d

def level (i : Index T R) (x : Tile d) : ℕ :=
  (base i.1.val d + x.val.2.2).toNat

def pos (i : Index T R) (x : Tile d) : Raw :=
  (base i.2.1.val d + sign (σ (i.1.val * width d)) * x.val.1,
   base i.2.2.val d + sign (σ (i.1.val * width d)) * x.val.2.1)

def place (a : Index T R × Tile d) := (level a.1 a.2, pos σ a.1 a.2)

theorem limits (x : Tile d) :
    |x.val.1| ≤ d ∧ |x.val.2.1| ≤ d ∧ |x.val.2.2| ≤ d := by
  simpa using (mem_cube 0 _ d).mp x.property

private theorem interval (i : ℕ) {a : ℤ} (h : |a| ≤ d) :
    (↑(i*width d) : ℤ) ≤ base i d + a ∧
      base i d + a < (↑((i+1)*width d) : ℤ) := by
  rw [Nat.succ_mul]
  unfold base width
  have := abs_le.mp h
  omega

private theorem signed (s : Bool) {a : ℤ} (h : |a| ≤ d) : |sign s * a| ≤ d := by
  cases s <;> simpa [sign] using h

theorem level_eq (i : Index T R) (x : Tile d) :
    (level i x : ℤ) = base i.1.val d + x.val.2.2 := by
  have e := (interval i.1.val (limits x).2.2).1
  exact Int.toNat_of_nonneg (by omega)

theorem level_bounds (i : Index T R) (x : Tile d) :
    i.1.val * width d ≤ level i x ∧ level i x < (i.1.val+1)*width d := by
  have e := interval i.1.val (limits x).2.2
  rw [← level_eq i x] at e
  exact_mod_cast e

theorem Regular.level {σ : ℕ → Bool} (h : Regular σ d) (i : Index T R) (x : Tile d) :
    σ (Prism.level i x) = σ (i.1.val * width d) :=
  h _ _ (level_bounds i x).1 (level_bounds i x).2

theorem level_lt (i : Index T R) (x : Tile d) : level i x < T*width d :=
  (level_bounds i x).2.trans_le (Nat.mul_le_mul_right _ i.1.isLt)

theorem pos_mem (i : Index T R) (x : Tile d) : pos σ i x ∈ square (R*width d) := by
  have aux (j : Fin R) {a : ℤ} (h : |a| ≤ d) :
      0 ≤ base j.val d+a ∧ base j.val d+a < (↑(R*width d) : ℤ) := by
    have e := interval j.val h
    have t := Nat.mul_le_mul_right (width d) (show j.val+1 ≤ R from j.isLt)
    omega
  exact mem_square.mpr ⟨aux _ (signed _ (limits x).1),aux _ (signed _ (limits x).2.1)⟩

theorem place_mem (a : Index T R × Tile d) :
    place σ a ∈ box (T*width d) (R*width d) :=
  mem_product.mpr ⟨mem_range.mpr (level_lt _ _),pos_mem σ _ _⟩

private theorem uniq {i j : ℕ} {x y : ℤ} (hx : |x| ≤ d) (hy : |y| ≤ d)
    (e : base i d + x = base j d + y) : i = j ∧ x = y := by
  have a := interval i hx
  have b := interval j hy
  rcases lt_trichotomy i j with h|rfl|h
  · have := Nat.mul_le_mul_right (width d) (show i+1 ≤ j from h)
    omega
  · exact ⟨rfl,add_left_cancel e⟩
  · have := Nat.mul_le_mul_right (width d) (show j+1 ≤ i from h)
    omega

theorem place_inj : Function.Injective (place (T := T) (R := R) (d := d) σ) := by
  rintro ⟨⟨i,m,n⟩,x⟩ ⟨⟨j,u,v⟩,y⟩ eq
  have l := congrArg (fun z => (z.1 : ℤ)) eq
  simp only [place,level_eq] at l
  obtain ⟨h,c⟩ := uniq (limits x).2.2 (limits y).2.2 l
  obtain rfl : i = j := Fin.ext h
  have eq₁ := congrArg (fun z => z.2.1) eq
  have eq₂ := congrArg (fun z => z.2.2) eq
  simp only [place,pos] at eq₁ eq₂
  let s := σ (i.val * width d)
  obtain ⟨a,p⟩ := uniq (signed s (limits x).1) (signed s (limits y).1) eq₁
  obtain ⟨b,q⟩ := uniq (signed s (limits x).2.1) (signed s (limits y).2.1) eq₂
  have ne : sign s ≠ 0 := by cases s <;> simp [sign]
  exact Prod.ext (Prod.ext rfl (Prod.ext (Fin.ext a) (Fin.ext b)))
    (Subtype.ext (Prod.ext (mul_left_cancel₀ ne p) (Prod.ext (mul_left_cancel₀ ne q) c)))

theorem image_place (T R d : ℕ) :
    univ.image (place (T := T) (R := R) (d := d) σ) = box (T*width d) (R*width d) := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun a _ => place_mem σ a) ?_
  rw [card_image_of_injective _ (place_inj σ)]
  simp only [card_univ,card_box,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    card_cube,width]
  exact le_of_eq (by ring)

end
end DiamondDimerizationEntropy.Prism
