module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalExcess.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalBackground
public import DiamondDimerizationEntropy.LocalPin

/-! Scalar excess is nonnegative on each layer. Subtracting the sheared background leaves exactly the signed response problem. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V : Flow (ZMod N)} {B g D r : ℝ} {q : Penalty (ZMod N)}

def baseline (N : ℕ) (σ : ℕ → Bool) (t : ℕ) (B g : ℝ) :=
  (∑ k ∈ range t, floorCost (σ k) B g)/N

def excess (V : Flow (ZMod N)) (σ : ℕ → Bool) (t : ℕ) (B g : ℝ) :=
  slice N 1 V σ t g - baseline N σ t B g

def score (q : Penalty (ZMod N)) (V : Flow (ZMod N)) (σ : ℕ → Bool) (t : ℕ)
    (B g : ℝ) := excess V σ t B g + q.cost (V.b 0)

theorem flat_cost (N : ℕ) [NeZero N] (σ : ℕ → Bool) (t : ℕ) (B g : ℝ) :
    slice N 1 (flat N σ B g) σ t g = baseline N σ t B g := by
  simp only [slice,baseline,Pi.one_apply,one_mul,atCost,Flow.row,flat,Pi.zero_apply,
    Fintype.expect_const]
  congr 1
  exact sum_congr rfl fun k _ => resting_cost _ _ _

theorem Scalar.layer (v : Scalar σ t B V) {k : ℕ} (h : k < t) (g : ℝ) :
    floorCost (σ k) B g ≤ 𝔼 x, atCost V σ g k x := by
  have e : (𝔼 x, V.row σ k x) = marks (σ k) B (𝔼 x, V.j k x) (𝔼 x, V.q k x) := by
    unfold Flow.row
    rw [← marks_avg univ_nonempty (σ k) (V.b (k+1)) (V.j k) (V.q k),v.mass h]
  have l := mean_mem univ_nonempty (fun x _ => v.free.ok k h x)
  rw [e] at l
  have a := jensen univ_nonempty (fun x _ => v.free.ok k h x)
  rw [e] at a
  simp only [atCost,expect_sub_distrib,← mul_expect]
  exact (floor_le l g).trans (sub_le_sub a le_rfl)

theorem Scalar.lower (v : Scalar σ t B V) (g : ℝ) :
    baseline N σ t B g ≤ slice N 1 V σ t g := by
  simp only [baseline,slice,Pi.one_apply,one_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun k hk => v.layer (mem_range.mp hk) g)
    (res_pos N).le

theorem Scalar.nonneg (v : Scalar σ t B V) (g : ℝ) : 0 ≤ excess V σ t B g :=
  sub_nonneg.mpr (v.lower g)

theorem score_flat (q : Penalty (ZMod N)) (σ : ℕ → Bool) (t : ℕ) (B g : ℝ) :
    score q (flat N σ B g) σ t B g = q.cost (fun _ => B) := by
  rw [score,excess,flat_cost,sub_self,zero_add]
  rfl

theorem Scalar.score_bound (v : Scalar σ (H*N) B V) (e : Tame q D)
    (hb : |B| ≤ 1/4) (g : ℝ) : score q V σ (H*N) B g ≤ 2*bill H g + D := by
  have t : (flat N σ B g).Admits σ (H*N) := fun k _ _ => resting_mem hb (σ k) g
  have c := (abs_le.mp (slice_bound t g)).1
  rw [flat_cost] at c
  unfold score excess
  linarith only [c,(abs_le.mp (slice_bound v.free.ok g)).2,(e.cost _ v.free.base).2]

end
end DiamondDimerizationEntropy.Localize
