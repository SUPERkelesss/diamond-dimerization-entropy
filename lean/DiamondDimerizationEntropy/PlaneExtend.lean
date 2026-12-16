module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneExtend.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneClass
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring

/-! Extend a height across consecutive translates of a closed fundamental strip. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open LogGeometry Set
noncomputable section

variable {l w d a b : ℝ} {U V : P → ℝ}

private theorem representative (hw : 0 < w) (l x : ℝ) :
    x - (⌊(x-l)/w⌋ : ℝ)*w ∈ Ico l (l+w) := by
  have h := (le_div_iff₀ hw).mp (Int.floor_le ((x-l)/w))
  have g := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one ((x-l)/w))
  constructor <;> linarith

theorem Period.eq_of_Ico (hu : Period w d U) (hv : Period w d V) (hw : 0 < w)
    (h : ∀ x ∈ Ico l (l+w), ∀ z, U (x,z) = V (x,z)) : U = V := by
  funext ⟨x,z⟩
  have hp : Function.Periodic (fun y => U (y,z) - V (y,z)) w := by
    intro y
    change U (y+w,z) - V (y+w,z) = U (y,z) - V (y,z)
    rw [hu,hv,add_sub_add_right_eq_sub]
  apply sub_eq_zero.mp
  exact ((hp.int_mul ⌊(x-l)/w⌋).sub_eq x).symm.trans
    (sub_eq_zero.mpr (h _ (representative hw l x) z))

theorem exists_periodic (hw : 0 < w) (U : P → ℝ)
    (hx : ∀ x ∈ Icc l (l+w), ∀ y ∈ Icc l (l+w), ∀ z,
      |U (x,z)-U (y,z)| ≤ a*|x-y|)
    (hz : ∀ x ∈ Icc l (l+w), ∀ z t, |U (x,z)-U (x,t)| ≤ b*|z-t|)
    (endpts : ∀ z, U (l+w,z) = U (l,z)+d) :
    ∃ V, Lip a b V ∧ Period w d V ∧ ∀ x ∈ Icc l (l+w), ∀ z, V (x,z) = U (x,z) := by
  let k (x : ℝ) := ⌊(x-l)/w⌋
  let q (x : ℝ) := x - (k x : ℝ)*w
  let V : P → ℝ := fun p => U (q p.1,p.2) + (k p.1 : ℝ)*d
  have hq (x : ℝ) : q x ∈ Icc l (l+w) := Ico_subset_Icc_self (representative hw l x)
  have hl : l ∈ Icc l (l+w) := ⟨le_rfl,by linarith⟩
  have hr : l+w ∈ Icc l (l+w) := ⟨hl.2,le_rfl⟩
  have hd : |d| ≤ a*w := by
    have h := hx _ hr _ hl 0
    rw [endpts,add_sub_cancel_left,add_sub_cancel_left,abs_of_pos hw] at h
    exact h
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hw
  have gap (x y z : ℝ) (h : k x < k y) : |V (x,z) - V (y,z)| ≤ a*|x-y| := by
    have hg : 0 ≤ (k y : ℝ) - k x - 1 := by
      have h' : (k x : ℝ) + 1 ≤ k y := by exact_mod_cast (show k x + 1 ≤ k y by omega)
      linarith
    have e : V (x,z) - V (y,z) =
        (U (q x,z)-U (l+w,z)) + (U (l,z)-U (q y,z)) -
          ((k y : ℝ) - k x - 1)*d := by
      rw [endpts]
      simp only [V]
      ring
    have h1 := hx _ (hq x) _ hr z
    have h2 := hx _ hl _ (hq y) z
    rw [abs_of_nonpos (sub_nonpos.mpr (hq x).2)] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr (hq y).1)] at h2
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
      (show |((k y : ℝ) - k x - 1)*d| ≤ ((k y : ℝ) - k x - 1)*(a*w) by
        rw [abs_mul, abs_of_nonneg hg]; exact mul_le_mul_of_nonneg_left hd hg)).trans ?_)
    refine le_trans (b := a*(y-x)) (le_of_eq ?_) ?_
    · unfold q; ring
    · rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) ha
  have per : Period w d V := by
    intro x z
    have hk : k (x+w) = k x + 1 := by
      unfold k
      rw [show (x+w-l)/w = (x-l)/w+1 by field_simp; ring, Int.floor_add_one]
    have eq : q (x+w) = q x := by unfold q; rw [hk]; push_cast; ring
    simp only [V,eq,hk]
    push_cast
    ring
  have same (x : ℝ) (hs : x ∈ Ico l (l+w)) (z : ℝ) : V (x,z) = U (x,z) := by
    have hk : k x = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (sub_nonneg.mpr hs.1) hw.le,(div_lt_one hw).mpr (by linarith [hs.2])⟩
    simp [V,q,hk]
  refine ⟨V,⟨?_,?_⟩,per,?_⟩
  · intro x y z
    rcases lt_trichotomy (k x) (k y) with h|h|h
    · exact gap x y z h
    · simp only [V,h,add_sub_add_right_eq_sub]
      have e : q x - q y = x - y := by unfold q; rw [h]; ring
      exact (hx _ (hq x) _ (hq y) z).trans (by rw [e])
    · rw [abs_sub_comm, abs_sub_comm x]
      exact gap y x z h
  · intro x z t
    simp only [V,add_sub_add_right_eq_sub]
    exact hz _ (hq x) z t
  · intro x hs z
    rcases hs.2.eq_or_lt with h|h
    · rw [h,per,endpts,same l ⟨le_rfl,by linarith⟩]
    · exact same x ⟨hs.1,h⟩ z

end
end DiamondDimerizationEntropy.PlaneClass
