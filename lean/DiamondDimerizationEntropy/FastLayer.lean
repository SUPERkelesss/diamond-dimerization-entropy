module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastLayer.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalComparison
public import DiamondDimerizationEntropy.DiamondSlice

/-! Additivity, positivity and uniform bounds for the layers of the finite scalar problem. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

def layer (V : Flow (ZMod N)) (σ : ℕ → Bool) (k : ℕ) (B g : ℝ) :=
  (𝔼 x, atCost V σ g k x) - floorCost (σ k) B g

theorem layers (V : Flow (ZMod N)) (σ : ℕ → Bool) (t : ℕ) (B g : ℝ) :
    excess V σ t B g = (∑ k ∈ range t, layer V σ k B g)/N := by
  simp only [excess,slice,baseline,Pi.one_apply,one_mul,layer,sum_sub_distrib,sub_div]

theorem layer_nn (v : Scalar σ t B V) (hk : k < t) (g : ℝ) : 0 ≤ layer V σ k B g :=
  sub_nonneg.mpr (v.layer hk g)

theorem layer_bound (v : Scalar σ t B V) (hb : |B| ≤ 1/4) (hk : k < t) (g : ℝ) :
    layer V σ k B g ≤ 2*(bulkP 0+|g|) := by
  have b := expect_le univ_nonempty fun x _ => le_of_abs_le (at_bound v.free.ok hk g x)
  have r := (abs_le.mp (at_bound (U := flat N σ B g) (σ := σ) (T := t)
    (fun i _ _ => resting_mem hb (σ i) g) hk g 0)).1
  change _ ≤ cost (σ k) B 0 (resting (σ k) B g)-g*resting (σ k) B g at r
  rw [resting_cost] at r
  unfold layer
  linarith only [b,r]

theorem excess_bound (v : Scalar σ t B V) (hb : |B| ≤ 1/4) (g : ℝ) :
    excess V σ t B g ≤ t*(2*(bulkP 0+|g|))/N := by
  rw [layers]
  refine div_le_div_of_nonneg_right ((sum_le_sum (s := range t)
    (fun i hi => layer_bound v hb (mem_range.mp hi) g)).trans_eq ?_) (res_pos N).le
  rw [sum_const,card_range,nsmul_eq_mul]

theorem cut (v : Scalar σ t B V) (h : k ≤ t) : Scalar σ k B V := ⟨v.free.cut h,v.mean⟩

theorem excess_cut (v : Scalar σ t B V) (h : k ≤ t) (g : ℝ) :
    excess V σ k B g ≤ excess V σ t B g := by
  rw [layers,layers]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (range_mono h)
    fun _ hi _ => layer_nn v (mem_range.mp hi) g) (res_pos N).le

theorem join_cost (V W : Flow (ZMod N)) (σ : ℕ → Bool) (t m : ℕ) (B g : ℝ) :
    excess (Mesh.join V t W) σ (t+m) B g =
      excess V σ t B g + excess W (rest σ t) m B g := by
  rw [layers,layers,layers,sum_range_add,add_div]
  congr 2
  · refine sum_congr rfl fun k hk => ?_
    simp only [layer,atCost,join_left (mem_range.mp hk)]
    simp only [Mesh.join,ite_eq_left (mem_range.mp hk)]
  refine sum_congr rfl fun k _ => ?_
  simp only [layer,atCost,join_right,rest]
  simp [Mesh.join]

theorem concatenate (v : Scalar σ t B V) (u : Scalar (rest σ t) m B W)
    (e : ∀ p, V.b t p = W.b 0 p) :
    Scalar σ (t+m) B (Mesh.join V t W) := by
  refine ⟨v.free.join u.free e,?_⟩
  simpa only [Mesh.join,ite_eq_left (Nat.zero_le t)] using v.mean

end
end DiamondDimerizationEntropy.Fast
