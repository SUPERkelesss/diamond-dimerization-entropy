module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowVary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastPrimitive

/-! Integrated control of short translations bounds the mean oscillation of sliding windows. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N l T d : ℕ} [NeZero L] [NeZero N] {σ τ : ℕ → Bool}
  {c g ζ δ η ε C : ℝ} {U V : Flow (Space L N)}
variable {κ t : ℝ} {m k : ℕ} {b : ZMod L → ℝ}

def traceCap (L : ℕ) (c g ζ : ℝ) := 2*size L c g + 2*ζ*2

def Vary (b : ZMod L → ℝ) (κ : ℝ) :=
  ∀ t : ℝ, 0 < t → κ ≤ t → ∀ j ≤ L, (j:ℝ)/L ≤ t^2 →
    gap (slide (j:ZMod L) b) b ≤ 68*t

theorem reference.vary {s : Bool} {z : 0 < ζ} (u : reference L N l T d (DiamondDimerizationEntropy.Blocks.axis s) c g ζ z.le U)
    (a : Rules N (X L N) (Y L N) T (traceCap L c g ζ) η)
    (hl : 0 < l) (e : η ≤ ζ*κ^2) (p : 0 ≤ κ) (r : (l:ℝ)/L ≤ κ^2) :
    Vary (profile (U.b 0)) κ := by
  intro t ht kt j hj jt
  have s := sq_le_sq₀ p ht.le |>.mpr kt
  have v : 2*η/(ζ*t) ≤ 2*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [e,mul_le_mul_of_nonneg_left s z.le]
  have w : 32*((j:ℝ)+l)/(L*t) ≤ 64*t := by
    rw [div_le_iff₀ (mul_pos (res_pos L) ht)]
    linarith only [(div_le_iff₀ (res_pos L)).mp jt,(div_le_iff₀ (res_pos L)).mp (r.trans s)]
  exact (u.shift (hr := z) a hl hj ht).trans (by linarith only [v,w])

theorem Vary.mono (a : Vary b κ) (e : κ ≤ δ) : Vary b δ :=
  fun t ht h => a t ht (e.trans h)

def oscillation (m : ℕ) (b : ZMod L → ℝ) (i : ZMod L) :=
  𝔼 j ∈ range m, |b (i+j)-b i|

omit [NeZero L] in
theorem oscillation_nonneg (m : ℕ) (b : ZMod L → ℝ) (i : ZMod L) :
    0 ≤ oscillation m b i := expect_nonneg fun _ _ => abs_nonneg _

theorem Vary.variation (a : Vary b κ) (hm : 0 < m) (ml : m ≤ L) (ht : 0 < t)
    (p : κ ≤ t) (q : (m:ℝ)/L ≤ t^2) :
    (𝔼 i, oscillation m b i) ≤ 68*t := by
  unfold oscillation
  rw [expect_comm]
  refine expect_le (nonempty_range_iff.mpr hm.ne') fun j hj => ?_
  have e := (mem_range.mp hj).le
  exact a t ht p j (e.trans ml) ((div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (res_pos L).le).trans q)

theorem ratio (e : k ∣ L) (hk : 0 < k) : ((L/k:ℕ):ℝ)/L = 1/(k:ℝ) := by
  rw [div_eq_div_iff (res_pos L).ne' (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_cancel e

theorem width_pos (e : k ∣ L) (hk : 0 < k) : 0 < L/k :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) e) hk


end
end DiamondDimerizationEntropy.Slow
