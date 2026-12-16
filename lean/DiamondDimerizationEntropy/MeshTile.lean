module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshTile.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSteps

/-! One raw tile and one vertical band have the same side length.
The constants below are independent of the torus dimensions. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism OpenRouting Finset
open scoped BigOperators
noncomputable section

def strip (d t : ℕ) := Ico (t*width d) ((t+1)*width d)

@[simp] theorem strip_card (d t : ℕ) : (strip d t).card = width d := by
  rw [strip,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]

theorem strip_ne (d t : ℕ) : (strip d t).Nonempty := by
  rw [← card_pos,strip_card]; exact Nat.succ_pos _

theorem strip_sum (d T : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (T*width d), f k = ∑ t ∈ range T, ∑ k ∈ strip d t, f k := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,← ih,strip,sum_range_add_sum_Ico _ (Nat.mul_le_mul_right _ (Nat.le_succ t))]

theorem strip_avg (d T : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (T*width d), f k = (width d:ℝ) * ∑ t ∈ range T, 𝔼 k ∈ strip d t, f k := by
  rw [strip_sum,mul_sum]
  exact sum_congr rfl fun t _ => by simpa using (card_mul_expect (strip d t) f).symm

variable {T R d t k : ℕ} {σ : ℕ → Bool}

theorem strip_iff : k ∈ strip d t ↔ k / width d = t := by
  have h : 0 < width d := Nat.succ_pos _
  rw [strip,mem_Ico,← Nat.le_div_iff_mul_le h,← Nat.div_lt_iff_lt_mul h]
  omega

theorem strip_of (k d : ℕ) : k ∈ strip d (k / width d) := strip_iff.mpr rfl

theorem strip_lt (ht : t < T) (hk : k ∈ strip d t) : k < T*width d :=
  (mem_Ico.mp hk).2.trans_le (Nat.mul_le_mul_right _ ht)

theorem strip_level (i : Index T R) (a : Tile d) : level i a ∈ strip d i.1.val :=
  mem_Ico.mpr (level_bounds i a)

theorem strip_sign (reg : Regular σ d) (h : k ∈ strip d t) :
    σ k = σ (t*width d) := reg _ _ (mem_Ico.mp h).1 (mem_Ico.mp h).2

theorem close_layers (i : Index T R) (a b : Tile d) (j : ℕ) :
    |((↑(level i a+j) : ℝ)-↑(level i b+j))| ≤ (width d:ℝ) := by
  have e := level_bounds i a
  have f := level_bounds i b
  rw [Nat.succ_mul] at e f
  have h : |(↑(level i a+j) : ℤ)-↑(level i b+j)| ≤ (width d:ℤ) := by rw [abs_le]; omega
  exact_mod_cast h

theorem close_points (σ : ℕ → Bool) (i : Index T R) (a b : Tile d) :
    |(pos σ i a).1 - (pos σ i b).1| ≤ (width d:ℤ) ∧
    |(pos σ i a).2 - (pos σ i b).2| ≤ (width d:ℤ) := by
  have e := limits a
  have f := limits b
  simp only [abs_le] at e f ⊢
  unfold pos sign width
  split <;> simp <;> omega

variable {G : Type} [AddCommGroup G] {x y : G} {ε : ℝ} {f : G → ℝ}

theorem Grad.tile (h : Grad x y ε f) (σ : ℕ → Bool) (i : Index T R) (a b : Tile d) (j : ℕ) :
    |f (coord x y σ (level i a+j) (pos σ i a)) -
      f (coord x y σ (level i b+j) (pos σ i b))| ≤ 5*width d*ε := by
  let p := pos σ i a
  let q := pos σ i b
  have e := h.jump_coord σ (level i a+j) p q
  have t := h.layers (proj x y q) σ (level i a+j) (level i b+j)
  refine (abs_sub_le _ (f (coord x y σ (level i a+j) q)) _).trans
    ((add_le_add e t).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  have m : |p.1-q.1| ≤ (width d:ℤ) ∧ |p.2-q.2| ≤ (width d:ℤ) := close_points σ i a b
  have bnd : |(↑(p.1-q.1-(p.2-q.2)) : ℝ)| + |(↑(p.1-q.1+(p.2-q.2)) : ℝ)| ≤
      4*width d := by
    have l : |p.1-q.1-(p.2-q.2)| + |p.1-q.1+(p.2-q.2)| ≤ 4*(width d:ℤ) := by
      linarith only [m.1,m.2,abs_sub (p.1-q.1) (p.2-q.2),abs_add_le (p.1-q.1) (p.2-q.2)]
    exact_mod_cast l
  linarith only [bnd,close_layers i a b j]

end
end DiamondDimerizationEntropy.Mesh
