module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastBundle.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastAnchor

/-! Averaging a four-component tilt commutes with projection and the transverse current. Convexity controls the full anchored cost of each cell. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
  {U : P → ℝ} {b j y : ℝ}
  {l K i : ℕ} [NeZero K] [NeZero l] {c : ℝ} {A : ℕ → ℕ → Tilt}

def bundle (l : ℕ) (A : ℕ → ℕ → Tilt) (i k : ℕ) :=
  𝔼 u ∈ range l, 𝔼 v ∈ range l, A (i*l+u) (k*l+v)

theorem projection_bundle (l : ℕ) [NeZero l] (A : ℕ → ℕ → Tilt) (i k : ℕ) :
    projection (bundle l A i k) = pair l (fun x z => projection (A x z)) i k := by
  simp only [bundle,projection,ScalarGrid.pair,ScalarGrid.coarse,expect_apply,expect_sub_distrib]

theorem direction_bundle (l : ℕ) [NeZero l] (A : ℕ → ℕ → Tilt) (i k : ℕ) :
    direction (bundle l A i k) = ScalarGrid.coarse l (fun x z => direction (A x z)) i k := by
  simp only [bundle,direction,ScalarGrid.coarse,expect_apply,expect_sub_distrib,
    expect_const (nonempty_range_iff.mpr (NeZero.ne l))]

theorem bundle_cost
    (h : ∀ u < l, ∀ v < l, A (i*l+u) (k*l+v) ∈ domain) :
    bundle l A i k ∈ domain ∧ charge (bundle l A i k) ≤
      ScalarGrid.coarse l (fun x z => charge (A x z)) i k := by
  have w := nonempty_range_iff.mpr (NeZero.ne l)
  have e := fun u (hu : u ∈ range l) v (hv : v ∈ range l) =>
    h u (mem_range.mp hu) v (mem_range.mp hv)
  have p := fun u hu => mean_mem w (e u hu)
  refine ⟨mean_mem w p,?_⟩
  exact (jensen w p).trans (expect_le_expect fun u hu => jensen w (e u hu))

omit [NeZero K] [NeZero l] in
theorem shifted_lt {u : ℕ} (h : i < K) (a : u < l) : i*l+u < K*l := by
  exact (Nat.add_lt_add_left a _).trans_le ((Nat.succ_mul i l).symm.le.trans
    (Nat.mul_le_mul_right l h))

omit [NeZero N] [NeZero K] in
theorem slope_bundle (v : Presents N (t*l) U (actual V)) (e : N = K*l) (a : i < K) (h : k < t) :
    projection (bundle l (field V) i k) = avg K l U i k := by
  subst N
  rw [projection_bundle]
  have b (u : ℕ) (hu : u ∈ range l) (w : ℕ) (hw : w ∈ range l) :=
    field_projection v (shifted_lt a (mem_range.mp hu)) (shifted_lt h (mem_range.mp hw))
  ext
  · exact expect_congr rfl fun u hu => expect_congr rfl fun w hw => congrArg Prod.fst (b u hu w hw)
  exact expect_congr rfl fun u hu => expect_congr rfl fun w hw => congrArg Prod.snd (b u hu w hw)

end
end DiamondDimerizationEntropy.Fast
