module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshApprox.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshShort
public import DiamondDimerizationEntropy.MeshWindow

/-! The double-square kernel preserves a potential up to its
oscillation on a rectangle of radius l in each coordinate. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset
open scoped BigOperators
noncomputable section

variable {X Y l : ℕ} {g : Rect X Y → ℝ} {L : ℝ}

theorem point_eq (X Y : ℕ) (p : Raw) :
    point X Y p = p.1 • east X Y + p.2 • north X Y := by
  ext <;> simp [point,east,north,zsmul_eq_mul]

theorem grad_point (hg : Grad (east X Y) (north X Y) L g) (p : Rect X Y)
    (v : Raw) (hv : |v.1| ≤ (l:ℤ) ∧ |v.2| ≤ (l:ℤ)) :
    |g (p+point X Y v)-g p| ≤ 2*l*L := by
  rw [point_eq]
  refine (hg.axis _ _ _).trans (mul_le_mul_of_nonneg_right ?_ hg.nonneg)
  exact_mod_cast (show |v.1|+|v.2| ≤ 2*(l:ℤ) by omega)

theorem kernel_support {z : Rect X Y} (h : kernel X Y l z ≠ 0) :
    ∃ v : Raw, (|v.1| ≤ (l:ℤ) ∧ |v.2| ≤ (l:ℤ)) ∧ z = point X Y v := by
  obtain ⟨p,hp,m⟩ := exists_ne_zero_of_expect_ne_zero h
  have e : z+point X Y p ∈ (square l).image (point X Y) := by
    by_contra ne
    exact m (ite_eq_right ne)
  obtain ⟨q,hq,eq⟩ := mem_image.mp e
  refine ⟨q-p,?_,add_right_cancel (b := point X Y p) ?_⟩
  · rw [mem_square] at hp hq
    simp only [Prod.fst_sub,Prod.snd_sub,abs_le]
    omega
  rw [← point_add,sub_add_cancel,eq]

variable [NeZero X] [NeZero Y]

theorem kernel_approx (hl : 0 < l) (hx : l ≤ X) (hy : l ≤ Y)
    (hg : Grad (east X Y) (north X Y) L g) : Approx (kernel X Y l) g (2*l*L) := by
  intro p
  have m := (has_kernel hl hx hy).right p
  have e : (𝔼 z, g z * kernel X Y l (z-p)) - g p =
      𝔼 z, (g z-g p) * kernel X Y l (z-p) := by
    simp only [sub_mul,expect_sub_distrib,← mul_expect,m,mul_one]
  rw [e]
  refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun z =>
    (2*l*L) * kernel X Y l (z-p)) fun z _ => ?_).trans_eq ?_)
  · by_cases ne : kernel X Y l (z-p) = 0
    · simp [ne]
    obtain ⟨v,hv,eq⟩ := kernel_support ne
    have t := grad_point hg p v hv
    rw [← eq,add_sub_cancel] at t
    have n := (kernel_bound hl X Y (z-p)).1
    rw [abs_mul,abs_of_nonneg n]
    exact mul_le_mul_of_nonneg_right t n
  rw [← mul_expect,m,mul_one]

end
end DiamondDimerizationEntropy.Mesh
