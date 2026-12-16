module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalBlend.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalSlice

/-! Cost and trace bounds for a small convex correction to a scalar field. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} {U V : Flow G} {t N H : ℕ} [NeZero N]
  {σ : ℕ → Bool} {B r : ℝ}

theorem blend_ok (u : U.Admits σ t) (v : V.Admits σ t) (hr : 0 ≤ r) (h : r ≤ 1) :
    (blend r U V).Admits σ t := by
  intro k hk p
  rw [row_blend]
  exact PairGraph.mix_mem (u k hk p) (v k hk p) (sub_nonneg.mpr h) hr (by ring)

theorem blend_base (u : ∀ p, |U.b 0 p| ≤ 1) (v : ∀ p, |V.b 0 p| ≤ 1)
    (hr : 0 ≤ r) (h : r ≤ 1) (p : G) : |(blend r U V).b 0 p| ≤ 1 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (u p) (sub_nonneg.mpr h))
    (mul_le_mul_of_nonneg_left (v p) hr)).trans_eq (by ring)

theorem blend_near (u : ∀ p, |U.b 0 p| ≤ 1) (v : ∀ p, |V.b 0 p| ≤ 1)
    (hr : 0 ≤ r) (p : G) : |(blend r U V).b 0 p - U.b 0 p| ≤ 2*r := by
  rw [show (blend r U V).b 0 p - U.b 0 p = r*(V.b 0 p-U.b 0 p) by
    simp only [blend,chord]; ring,abs_mul,abs_of_nonneg hr]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (v p) (u p)).trans_eq (by norm_num))) hr

variable [Fintype G]

theorem slice_mix (u : U.Admits σ t) (v : V.Admits σ t)
    (hr : 0 ≤ r) (h : r ≤ 1) (N : ℕ) (g : ℝ) :
    slice N 1 (blend r U V) σ t g ≤
      (1-r)*slice N 1 U σ t g + r*slice N 1 V σ t g := by
  simp only [slice,Pi.one_apply,one_mul,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib,
    mul_expect,← expect_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun k hk => expect_le_expect fun p _ => ?_
  rw [atCost,row_blend,atCost,atCost]
  change _ - g*((1-r)*U.q k p + r*V.q k p) ≤ _
  linarith only [charge_mix (u k (mem_range.mp hk) p) (v k (mem_range.mp hk) p) hr h]

theorem slice_fee [Nonempty G] (u : U.Admits σ (H*N)) (v : V.Admits σ (H*N))
    (hr : 0 ≤ r) (h : r ≤ 1) (g : ℝ) :
    slice N 1 (blend r U V) σ (H*N) g ≤ slice N 1 U σ (H*N) g + 2*r*bill H g := by
  refine (slice_mix u v hr h N g).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (slice_bound u g)).1 hr,
    mul_le_mul_of_nonneg_left (abs_le.mp (slice_bound v g)).2 hr]

end
end DiamondDimerizationEntropy.Localize
