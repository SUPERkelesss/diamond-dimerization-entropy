module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowMargins.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowStrip

/-! Averaging excludes neighborhoods of both jumps and strips with excessive variation at the same time. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open scoped BigOperators
noncomputable section

variable {L N i m k l p j : ℕ} [NeZero L] [NeZero N] {b : ZMod L → ℝ} {v : Space L N → ℝ}
  {κ ι δ a c g B : ℝ}

theorem no_wrap {y : ZMod L} (h : i ≤ (y+i).val) : y.val+i = (y+i).val := by
  have l : (y+i).val-i < L := (Nat.sub_le _ _).trans_lt (ZMod.val_lt _)
  have e : (((y+i).val-i:ℕ) : ZMod L) = y := by
    rw [Nat.cast_sub h,ZMod.natCast_zmod_val,add_sub_cancel_right]
  exact (congrArg (· + i) ((congrArg ZMod.val e).symm.trans
    (ZMod.val_natCast_of_lt l))).trans (Nat.sub_add_cancel h)

theorem strip_clear {z : ZMod L} (t : clear (L/2) (k+m+l) z) {y : ZMod (L*N)}
    (h : ∃ i < k*N, strip N (z.val+k) m (y+(i:ZMod (L*N))) ≠ 0) :
    clear (edge L N) (1+l*N) y := by
  obtain ⟨i,hi,b⟩ := h
  obtain ⟨v,w⟩ := strip_interval b
  rw [Nat.add_mul] at v
  rw [Nat.add_mul,Nat.add_mul] at w
  have x := no_wrap (show i ≤ (y+i).val by omega)
  have endpt : y.val+(1+l*N) ≤ (z.val+(k+m+l))*N := by
    simp only [Nat.add_mul]
    omega
  refine ⟨endpt.trans_lt (Nat.mul_lt_mul_of_pos_right t.1 (NeZero.pos N)),?_⟩
  rcases t.2 with left|right
  · exact Or.inl (endpt.trans_lt (Nat.mul_lt_mul_of_pos_right left (NeZero.pos N)))
  exact Or.inr ((Nat.mul_le_mul_right N right).trans (by omega))

theorem strip_affine {z : ZMod L} (t : clear (L/2) (k+m+l) z) (hl : 0 < l) (c g : ℝ) :
    Neighborhood (k*N) (strip N (z.val+k) m) (signal L N l c g) (g/N) := by
  intro y hy
  rw [signal_step hl (strip_clear t hy),sub_sub_cancel]

/-- A small mean absolute profile and a translation modulus give
one clean, almost constant strip with a small signed mean. -/
theorem find_strip (hk : 0 < κ) (hi : 0 < ι) (ha : 0 < a)
    (hm : 0 < m) (ml : m ≤ L) (bp : (m:ℝ)/L ≤ κ^2)
    (r : Vary b κ) (s : (𝔼 i, |b i|) ≤ a/2)
    (f : 2*(↑(k+m+l)/(L:ℝ)) + 68*κ/ι < 1/2) :
    ∃ z : ZMod L, clear (L/2) (k+m+l) z ∧
      |b (z+k)| ≤ a ∧ oscillation m b (z+k) ≤ ι := by
  by_contra! bad
  let n := k+m+l
  have t (z : ZMod L) : 1 ≤
      |b (z+k)|/a+(hit L n z + hit (L/2) n z)+oscillation m b (z+k)/ι := by
    have h := hit_nonneg L n z
    have y := hit_nonneg (L/2) n z
    have v := div_nonneg (oscillation_nonneg m b (z+k)) hi.le
    have w := div_nonneg (abs_nonneg (b (z+k))) ha.le
    by_cases clean : clear (L/2) n z
    · by_cases u : |b (z+k)| ≤ a
      · have x : 1 < oscillation m b (z+k)/ι := (one_lt_div hi).mpr (bad z clean u)
        linarith only [x,w,h,y]
      have x := (one_lt_div ha).mpr (lt_of_not_ge u)
      linarith only [x,v,h,y]
    linarith only [v,w,unclean clean]
  have y := expect_le_expect (s := univ) fun z _ => t z
  rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,Fintype.expect_const,← expect_div,
    ← expect_div,slide_mean (k:ZMod L) (oscillation m b),slide_mean (k:ZMod L) (fun z => |b z|)] at y
  have v := div_le_div_of_nonneg_right (r.variation hm ml hk le_rfl bp) hi.le
  have e : (𝔼 i, |b i|)/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith only [s])
  change 2*((n:ℝ)/L)+68*κ/ι < 1/2 at f
  linarith only [y,e,hit_mean (M := L) L n,hit_mean (M := L) (L/2) n,v,f]

end
end DiamondDimerizationEntropy.Slow
