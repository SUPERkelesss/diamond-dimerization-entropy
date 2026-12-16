module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalMask.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalPower
public import DiamondDimerizationEntropy.LocalWork

/-! Selecting an interval and the part of its top trace close to the
desired mean. Only the vertical trace of the slow field enters the
cutoff. No regularity of the scalar trial is required. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {M m : ℕ} {w b : ZMod M → ℝ} {K B : ℝ}

def Binary (w : ZMod M → ℝ) := ∀ y, w y = 0 ∨ w y = 1

theorem Binary.pos (a : Binary w) (y) : 0 ≤ w y := by rcases a y with e|e <;> simp [e]
theorem Binary.le (a : Binary w) (y) : w y ≤ 1 := by rcases a y with e|e <;> simp [e]
theorem Binary.abs (a : Binary w) (y) : |w y| ≤ 1 := by rw [abs_of_nonneg (a.pos y)]; exact a.le y

def gate (K B v : ℝ) := max (1-K*|v-B|) 0

def level (m : ℕ) (K B : ℝ) (w b : ZMod M → ℝ) (p : ZMod M) :=
  min (running m 1 w p) (gate K B (b p))

def mask (m : ℕ) (K B : ℝ) (w b : ZMod M → ℝ) (p : ZMod M) :=
  (level m K B w b p)^4

theorem level_nonneg (a : Binary w) (m : ℕ) (K B : ℝ) (b : ZMod M → ℝ) (p) :
    0 ≤ level m K B w b p :=
  le_min (expect_nonneg fun _ _ => a.pos _) (le_max_right _ _)

theorem level_le (a : Binary w) (hm : 0 < m) (K B : ℝ) (b : ZMod M → ℝ) (p) :
    level m K B w b p ≤ 1 :=
  (min_le_left _ _).trans (expect_le (nonempty_range_iff.mpr hm.ne') fun _ _ => a.le _)

theorem level_near (a : Binary w) {r : ℝ} (k : 2 ≤ K) (good : 16 ≤ K*r^2)
    (m : ℕ) {p} (h : level m K B w b p ≠ 0) : |b p-B| ≤ r^2/16 := by
  have t := (lt_of_le_of_ne (level_nonneg a m K B b p) (Ne.symm h)).trans_le
    (min_le_right _ _ : level m K B w b p ≤ gate K B (b p))
  have e : 0 < 1-K*|b p-B| := (lt_max_iff.mp t).resolve_right (lt_irrefl _)
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < K)).mp
  linarith only [e,good]

theorem level_step (a : Binary w) (hm : 0 < m) (k : 2 ≤ K)
    (h : ∀ y, |b (y+1)-b y| ≤ 2/m) (B : ℝ) (p : ZMod M) :
    |level m K B w b p - level m K B w b (p-1)| ≤ 2*K/m := by
  refine inf_contract ?_ (sup_contract ?_ (by rw [sub_self,abs_zero]; exact div_nonneg (by linarith) (Nat.cast_nonneg _)))
  · have e := running_step hm 1 a.abs (p-1)
    rw [sub_add_cancel,mul_one] at e
    exact e.trans (div_le_div_of_nonneg_right (by linarith : 2 ≤ 2*K) (Nat.cast_nonneg _))
  have e := h (p-1)
  rw [sub_add_cancel] at e
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0 ≤ K)]
  have z := abs_abs_sub_abs_le (b (p-1)-B) (b p-B)
  rw [sub_sub_sub_cancel_right,abs_sub_comm (b (p-1)) (b p)] at z
  exact (mul_le_mul_of_nonneg_left (z.trans e) (by linarith : 0 ≤ K)).trans_eq (by ring)

def Neighborhood (m : ℕ) (w f : ZMod M → ℝ) (g : ℝ) :=
  ∀ y, (∃ i < m, w (y+(i:ZMod M)) ≠ 0) → f y - f (y+1) = g

theorem Neighborhood.affine {g : ℝ} {f : ZMod M → ℝ}
    (h : Neighborhood m w f g) (K B : ℝ) (b : ZMod M → ℝ) :
    AffineOn f (mask m K B w b) g := by
  intro y hy
  apply h
  by_contra! ne
  have e : running m 1 w y = 0 := by
    simp only [running,nsmul_eq_mul,mul_one]
    exact expect_eq_zero fun i hi => ne i (mem_range.mp hi)
  apply hy
  rw [mask,level,gate,e,min_eq_left (le_max_right _ _)]
  norm_num

end
end DiamondDimerizationEntropy.Localize
