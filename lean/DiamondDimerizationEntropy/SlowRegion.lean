module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowRegion.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowClearance

/-! A clean strip of small mean and low oscillation gives a room for localization. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open scoped BigOperators
noncomputable section

variable {A H N p T d n : ℕ} [NeZero A] [NeZero N] {b : ZMod (A^11) → ℝ}
  {v : Space (A^11) N → ℝ} {U : Flow (Space (A^11) N)}
  {κ ι γ ζ η α D δ a c g B r K : ℝ}

theorem Radius.square (e : Radius p ι δ κ) (d : δ ≤ 1) : κ^2 ≤ δ := by
  have f := mul_le_mul_of_nonneg_left (e.le.trans d) e.strict.le
  rw [pow_two]
  exact f.trans ((mul_one _).trans_le e.le)

namespace Clearance
variable (h : Clearance A H p r K c g ι κ) (e : Radius p ι δ κ) (v : Space (A^11) N → ℝ)
  (dv : p ∣ A^11)
include h e dv

theorem room {z : ZMod (A^11)} (y : clear (A^11/2) (A^4+A^11/p+A^9) z)
    (N : ℕ) [NeZero N] :
    let w := strip (L := A^11) N (z.val+A^4) (A^11/p)
    Room A H N r K c g ι w ∧ Tiled N w ∧ area w = 1/(p:ℝ) := by
  intro w
  have b : z.val+A^4+A^11/p ≤ A^11 := by
    have t := y.1
    omega
  have eq : area w = 1/(p:ℝ) := (strip_area b (width_pos dv e.pos)).trans (ratio dv e.pos)
  have pp := e.pos
  have ap := res_pos A
  have np := res_pos N
  refine ⟨⟨h.scales,⟨strip_binary _ _,by rw [eq]; positivity⟩,h.pos,h.tiny,h.height,h.correction,
    ?_,h.contract,?_,by rw [eq]; exact h.work,strip_affine y (pow_pos (NeZero.pos A) _) c g⟩,
    strip_tiled _ _,eq⟩
  · rw [eq]
    exact le_trans (le_of_eq (by push_cast; field_simp)) h.block
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (strip_gap _ _) (by positivity : (0:ℝ) ≤ 2*↑(A^4*N))).trans
    (le_trans (le_of_eq ?_) h.rim)
  push_cast
  field_simp
  norm_num

theorem lost (d : δ ≤ 1) :
    2*(↑(A^4+A^11/p+A^9)/(↑(A^11):ℝ)) + 68*κ/ι ≤ 7*δ := by
  have s := e.square d
  have a := h.wash.trans s
  have l := (ratio dv e.pos).trans_le (e.tiny.trans s)
  have q : A^4 ≤ A^9 := Nat.pow_le_pow_right (NeZero.pos A) (by decide)
  have r := (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr q)
    (Nat.cast_nonneg (A^11))).trans a
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [l,a,r,e.loss]

theorem pick (d : δ ≤ 1) (ha : 0 < a) (tiny : 7*δ < 1/2)
    (s : (𝔼 i, |profile v i|) ≤ a/2) (r' : Vary (profile v) κ) :
    ∃ B, |B| ≤ a ∧ ∃ w : ZMod (A^11*N) → ℝ,
      Room A H N r K c g ι w ∧ Tiled N w ∧ area w = 1/(p:ℝ) ∧
      deviation w (coarse v) B ≤ area w*ι := by
  have mp := width_pos dv e.pos
  obtain ⟨z,t,y,x⟩ := find_strip e.strict h.pos ha mp (Nat.div_le_self _ _)
    ((ratio dv e.pos).trans_le e.tiny) r' s ((h.lost e dv d).trans_lt tiny)
  obtain ⟨u,i,j⟩ := h.room e dv t N
  have f : z.val+A^4+A^11/p ≤ A^11 := by
    have b := t.1
    omega
  refine ⟨_,y,_,u,i,j,?_⟩
  have q := strip_deviation f mp v
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at q
  rw [q,strip_area f mp]
  exact mul_le_mul_of_nonneg_left x (by positivity)

end Clearance

end
end DiamondDimerizationEntropy.Slow
