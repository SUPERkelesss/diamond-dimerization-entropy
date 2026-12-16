module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshWindow.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSteps

/-! A normalized triangular kernel on the discrete torus, realized as
two averages on a square. Its mass, height and one-step increments
will control smoothing independently of the number of lattice sites. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset
open scoped BigOperators
noncomputable section

def height (X Y l : ℕ) := (X:ℝ)*Y/(l*l)

def window (X Y l : ℕ) (z : Rect X Y) :=
  if z ∈ (square l).image (point X Y) then height X Y l else 0

def kernel (X Y l : ℕ) (z : Rect X Y) :=
  𝔼 p ∈ square l, window X Y l (z+point X Y p)

variable {X Y l : ℕ}

theorem window_bound (X Y l : ℕ) (z : Rect X Y) :
    0 ≤ window X Y l z ∧ window X Y l z ≤ height X Y l := by
  unfold window height
  split <;> constructor <;> first | exact le_rfl | positivity

theorem kernel_bound (hl : 0 < l) (X Y : ℕ) (z : Rect X Y) :
    0 ≤ kernel X Y l z ∧ kernel X Y l z ≤ height X Y l :=
  ⟨expect_nonneg fun _ _ => (window_bound _ _ _ _).1,
    expect_le (square_ne hl) fun _ _ => (window_bound _ _ _ _).2⟩

private theorem side_change (hl : 0 < l) (f : ℤ → ℝ) {M : ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    |𝔼 i ∈ Ico (0:ℤ) l, (f (i+1)-f i)| ≤ M/l := by
  have le := telescope 0 l f
  rw [zero_add] at le
  rw [expect_eq_sum_div_card,le,abs_div,Int.card_Ico,sub_zero,Int.toNat_natCast,
    abs_of_pos (Nat.cast_pos.mpr hl : 0 < (l:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (h _).1).trans (h _).2,(sub_le_self _ (h _).1).trans (h _).2⟩)
    (by positivity)

theorem kernel_grad (hl : 0 < l) (X Y : ℕ) :
    Grad (east X Y) (north X Y) (height X Y l/l) (kernel X Y l) := by
  intro z v hv
  have ne : (Ico (0:ℤ) l).Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  simp only [kernel,← expect_sub_distrib,square,expect_product]
  rcases hv with rfl|rfl
  · rw [expect_comm]
    refine (abs_expect_le _ _).trans (expect_le ne fun j _ => ?_)
    have e (i : ℤ) : z + east X Y + point X Y (i,j) = z + point X Y (i+1,j) := by
      ext <;> simp [east,point]
      ring
    simp only [e]
    exact side_change hl (fun i => window X Y l (z+point X Y (i,j))) fun _ =>
      window_bound _ _ _ _
  refine (abs_expect_le _ _).trans (expect_le ne fun i _ => ?_)
  have e (j : ℤ) : z + north X Y + point X Y (i,j) = z + point X Y (i,j+1) := by
    ext <;> simp [north,point]
    ring
  simp only [e]
  exact side_change hl (fun j => window X Y l (z+point X Y (i,j))) fun _ =>
    window_bound _ _ _ _

variable [NeZero X] [NeZero Y]

theorem window_mass (hl : 0 < l) (hx : l ≤ X) (hy : l ≤ Y) :
    (𝔼 z, window X Y l z) = 1 := by
  have px := hl.trans_le hx
  have py := hl.trans_le hy
  rw [expect_eq_sum_div_card,card_univ,rect_card]
  simp only [window,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    card_image_of_injOn (point_inj hx hy),card_square,height,Nat.cast_mul]
  field_simp

theorem has_kernel (hl : 0 < l) (hx : l ≤ X) (hy : l ≤ Y) :
    Kernel (east X Y) (north X Y) (height X Y l/l) (kernel X Y l) := by
  refine ⟨fun z => (kernel_bound hl _ _ z).1,?_,kernel_grad hl _ _⟩
  unfold kernel
  rw [expect_comm]
  have m (p : Raw) : (𝔼 z, window X Y l (z+point X Y p)) = 1 :=
    (Fintype.expect_equiv (Equiv.addRight (point X Y p)) _ _ (fun z => rfl)).trans
      (window_mass hl hx hy)
  simp only [m,expect_const (square_ne hl)]

end
end DiamondDimerizationEntropy.Mesh
