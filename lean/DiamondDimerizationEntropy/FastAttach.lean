module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastAttach.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastTube
public import DiamondDimerizationEntropy.FastVertical

/-! A bridge to the constant normal trace of depth at most one period. Taking only a small fraction of a period makes the coarse cost bound sufficient. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

/-- A small reserve is needed near the saturated top vertex.
The preceding field will be mixed with its own background before this cut. -/
def Ready (f : ZMod N → ℝ) (δ : ℝ) :=
  ∀ x, -(1:ℝ)/4 ≤ f x ∧ f x ≤ 3/4-δ

theorem attach (a : Interior B g h) {f : ZMod N → ℝ} (hf : Ready f δ) (hd : 0 < δ) (hu : δ ≤ 1/2) (e : (𝔼 x, f x) = B)
    (hm : 0 < m) (small : N*spread f B ≤ m*δ) :
    ∃ V, Scalar up m B V ∧ V.b 0 = f ∧ ∀ x, V.b m x = B := by
  have z : (𝔼 x, (f x-B)) = 0 := by rw [expect_sub_distrib,Fintype.expect_const,e,sub_self]
  obtain ⟨j,b,d⟩ := solve z hm small
  let V := link m f j B
  have o : V.b 0 = f := by ext x; simp [V,link]
  have mb : 0 < (m:ℝ) := by positivity
  refine ⟨V,⟨⟨?_,?_,by
    rw [o]
    intro x
    rw [abs_le]
    constructor <;> linarith [(hf x).1,(hf x).2]⟩,by rw [o]; exact e⟩,o,?_⟩
  · intro k _ x
    have zero (q : ZMod N → ℝ) : diff 0 q x = 0 := by simp [diff]
    simp only [V,link,d,zero,Nat.cast_add,Nat.cast_one]
    ring
  · intro k hk x
    have l : (↑(k+1):ℝ)/m ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) mb.le
    have nn : (0:ℝ) ≤ ↑(k+1)/m := by positivity
    have z := sub_nonneg.mpr l
    have y : -(1:ℝ)/4 ≤ B ∧ B ≤ 3/4-δ := by
      constructor <;> linarith [abs_le.mp a.bound]
    have u : -(1:ℝ)/4 ≤ V.b (k+1) x ∧ V.b (k+1) x ≤ 3/4-δ := by
      simp only [V,link]
      constructor
      · linarith only [mul_le_mul_of_nonneg_left (hf x).1 z,mul_le_mul_of_nonneg_left y.1 nn]
      linarith only [mul_le_mul_of_nonneg_left (hf x).2 z,mul_le_mul_of_nonneg_left y.2 nn]
    refine marks_mem.mpr ⟨u.1,le_rfl,?_⟩
    change |j x| ≤ 1/2+1/4-V.b (k+1) x
    linarith only [u.2,b x]
  intro x
  simp [V,link,div_self mb.ne']

theorem short_return (g : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) (he : 0 < ε) :
    ∃ u > 0, ∀ᶠ N in atTop, ∀ [NeZero N] {B h : ℝ} {f : ZMod N → ℝ},
      Interior B g h → Ready f δ → (𝔼 x, f x) = B → spread f B ≤ u →
      ∃ m ≤ N, ∃ V, Scalar up m B V ∧ V.b 0 = f ∧ (∀ x, V.b m x = B) ∧
        excess V up m B g ≤ ε := by
  obtain ⟨R,p⟩ := exists_nat_gt (2*(bulkP 0+|g|)/ε)
  have rp : 0 < (R:ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) (add_nonneg bulk_nonneg (abs_nonneg _))) he.le) p
  have hr := Nat.cast_pos.mp rp
  refine ⟨δ/(2*R:ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with N n
  intro inst B h f a hf e d
  let m := N/R
  have hm : 0 < m := Nat.div_pos n hr
  have c : (N:ℝ) ≤ 2*(m:ℝ)*R := by
    have l : N < (m+1)*R := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self m)
    exact_mod_cast l.le.trans (Nat.mul_le_mul_right R (by omega : m+1 ≤ 2*m))
  have s : N*spread f B ≤ m*δ := by
    apply (mul_le_mul_of_nonneg_left d (res_pos N).le).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right c hd.le]
  obtain ⟨V,v,b,t⟩ := attach a hf hd hu e hm s
  refine ⟨m,Nat.div_le_self _ _,V,v,b,t,(excess_bound v a.bound g).trans ?_⟩
  rw [div_le_iff₀ (res_pos N)]
  have b' : (m:ℝ)*R ≤ N := by exact_mod_cast Nat.div_mul_le_self N R
  have l := (div_lt_iff₀ he).mp p
  linarith only [mul_le_mul_of_nonneg_left b' he.le,mul_le_mul_of_nonneg_left l.le
    (Nat.cast_nonneg (α := ℝ) m)]

end
end DiamondDimerizationEntropy.Fast
