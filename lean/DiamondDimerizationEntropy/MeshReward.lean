module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshReward.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshScale
public import DiamondDimerizationEntropy.PrismScore

/-! The bottom term in the same normalization as one compressed
layer. We keep the smoothing error of the chosen potential explicit. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {K g : G → ℝ}
  {P H T d : ℕ} {σ : ℕ → Bool} {A : Rows} {ε δ r L : ℝ}

def Approx (K g : G → ℝ) (δ : ℝ) := ∀ w, |(𝔼 z, g z * K (z-w)) - g w| ≤ δ

def pairing (x y : G) (P : ℕ) (g : G → ℝ) (A : Rows) :=
  𝔼 p ∈ square P, g (proj x y p) * bottom A p

def amount (d T P : ℕ) (f : ℕ → Raw → ℝ) :=
  ∑ t ∈ range T, 𝔼 k ∈ strip d t, 𝔼 p ∈ square P, f k p

def potential (x y : G) (d : ℕ) (g : G → ℝ) (p : Raw) :=
  (width d:ℝ)*g (proj x y p)

def unit (d P : ℕ) := (width d:ℝ)*P*P

theorem unit_pos (d : ℕ) (hp : 0 < P) : 0 < unit d P := by unfold unit width; positivity

omit [Fintype G] in
theorem score_eq (x y : G) (d T P : ℕ) (g : G → ℝ) (A : Rows) (f : ℕ → Raw → ℝ) :
    score (T*width d) P (potential x y d g) A f =
      unit d P*(pairing x y P g A - amount d T P f) := by
  have s (h : Raw → ℝ) :
      ∑ p ∈ square P, h p = (P:ℝ)*P*(𝔼 p ∈ square P, h p) := by
    simpa only [card_square,Nat.cast_mul] using (card_mul_expect (square P) h).symm
  rw [score,unit,mul_sub,amount,total,reward,pairing]
  congr 1
  · simp only [potential,mul_assoc,← mul_sum]
    rw [s]; ring
  rw [strip_avg]
  simp only [s,← mul_expect,← mul_sum]
  ring

theorem bottom_smear (a : Torus σ H P A) (c : Chart x y P) (hp : 0 < P) (hh : 0 < H)
    (h : Kernel x y ε K) (z : G) :
    (collect x y σ (outgoing x y P σ K A)).b 0 z =
      𝔼 p ∈ square P, K (z-proj x y p) * bottom A p := by
  change down x y (σ 0) (outgoing x y P σ K A 0) z = _
  have w := (h.chart c hp σ 0 z).one
  rw [incoming_down a c hp h hh,B]
  simp only [incoming,sample,weighted,bottom,mul_sub,expect_sub_distrib,← expect_mul,
    coord_zero] at w ⊢
  rw [w,one_mul]

theorem paired (a : Torus σ H P A) (c : Chart x y P) (hp : 0 < P) (hh : 0 < H)
    (h : Kernel x y ε K) (hg : Approx K g δ) :
    |(𝔼 z, g z * (collect x y σ (outgoing x y P σ K A)).b 0 z) - pairing x y P g A| ≤ δ := by
  simp only [bottom_smear a c hp hh h,mul_expect,← mul_assoc]
  rw [expect_comm]
  apply abs_mean (square_ne hp)
  intro p m
  rw [← expect_mul,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((bottom_bound (a.valid _) hh m).trans (by norm_num))).trans (hg _)

theorem scaled_pair (a : Torus σ H P A) (c : Chart x y P) (hp : 0 < P) (hh : 0 < H)
    (h : Kernel x y ε K) (hg : Approx K g δ) (bg : ∀ z, |g z| ≤ L)
    (hr : 0 ≤ r) (d : ℕ) :
    pairing x y P g A ≤
      (𝔼 z, g z * (((collect x y σ (outgoing x y P σ K A)).compress d).scale (1-r)).b 0 z)
        + r*L + δ := by
  let U := collect x y σ (outgoing x y P σ K A)
  have l (z) : |U.b 0 z| ≤ 1 := by
    have t := sample_mem (f := fun p => A 0 p true) h c hp σ 0 (fun p _ => a.ok 0 p true) z
    change |down x y (σ 0) (outgoing x y P σ K A 0) z| ≤ 1
    rw [incoming_down a c hp h hh]
    have e := t.1 3; rw [B,abs_le]; unfold incoming; constructor <;> linarith
  have e : (𝔼 z, g z * U.b 0 z) ≤
      (𝔼 z, g z * ((U.compress d).scale (1-r)).b 0 z) + r*L := by
    rw [← sub_le_iff_le_add',← expect_sub_distrib]
    refine expect_le univ_nonempty fun z _ => ?_
    simp only [Flow.scale,Flow.compress,zero_mul]
    rw [show g z*U.b 0 z-g z*((1-r)*U.b 0 z) = r*(g z*U.b 0 z) by ring]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hr
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (l z)).trans (bg z)
  exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (paired a c hp hh h hg)).2).trans
    (add_le_add_left e _)

end
end DiamondDimerizationEntropy.Mesh
