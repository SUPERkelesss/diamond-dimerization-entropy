module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalExchange.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalRoom
public import DiamondDimerizationEntropy.LocalMatch

/-! Finite two-scale exchange estimate. Both the action loss and the trace discrepancy are proportional to the area being tested. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {A N H T : ℕ} [NeZero A] [NeZero N] {σ : ℕ → Bool}
  {U : Flow (Space (A^11) N)} {V : Flow (ZMod N)}
  {w : ZMod (A^11*N) → ℝ} {r c g K B : ℝ} {δ : ℝ}

def miss (K δ : ℝ) := (2*factor K + 6)*δ
def toll (H : ℕ) (g r K δ : ℝ) := δ + 2*bill H g*factor K*δ + 4*H*r*bulkP 0

def tracks {M N : ℕ} [NeZero M] (w : ZMod M → ℝ) (b : Rect N M → ℝ) (v : ZMod N → ℝ)
    (e : ℝ) :=
  ∀ x, deviation w (fun y => b (x,y)) (v x) ≤ area w*e

namespace Room
variable (a : Room A H N r K c g δ w)
  (u : Sealed (X (A^11) N) (Y (A^11) N) 1 σ T U)
  (h : H*N ≤ T) (hb : |B| ≤ 1)
  (good : deviation w (coarse (U.b 0)) B ≤ area w*δ)

include a u h in
theorem step (B : ℝ) (y) :
    ↑(H*N)*|diff 1 (select A H K B w (process A r U)) y| ≤ δ := by
  have p := mask_step a.region.bit (mpos A N) a.scales.k (a.scales.step u h) B y
  refine (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) (H*N))).trans
    (le_trans (le_of_eq ?_) a.correction)
  push_cast
  have := res_pos N
  field_simp; ring

include a u h hb good in
theorem exchange (v : Trial σ (H*N) B r V) :
    ∃ W, Sealed (X (A^11) N) (Y (A^11) N) 1 σ T W ∧
      tracks w (W.b 0) (V.b 0) (miss K δ) ∧
      net N U σ T (data (A^11) N (A^9) c g) +
          slice N (vertical N w) (process A r U) σ (H*N) g ≤
        net N W σ T (data (A^11) N (A^9) c g) +
          area w*(slice N 1 V σ (H*N) g + toll H g r K δ) := by
  let S := process A r U
  let χ := select A H K B w S
  have p := a.scales.patch u h v a.region.bit
  have d : gap χ w ≤ area w * (factor K*δ) := a.cutoff u h hb good
  refine ⟨_,p.valid,?_,?_⟩
  · intro x
    refine (p.matching a.region.bit (a.step u h B) x).trans ?_
    unfold miss
    linarith only [a.cutoff u h hb good,a.along u h hb good le_rfl]
  have s := a.scales.valid u
  have m := (projected_value s.ok p.fits.le h (signal (A^11) N (A^9) c g) g).trans
    (p.value (a.affine.affine K B ((collapse S).b (H*N))))
  have l := slice_change s.ok h le_rfl (vertical N w) (vertical N χ) g
  rw [vertical_gap,gap_comm w] at l
  have b := mul_le_mul_of_nonneg_left d (bill_nn H g)
  have l' := le_of_abs_le (l.trans b)
  have f := le_of_abs_le ((weight_change v.free.ok χ w g).trans b)
  have e := a.fee_le B S
  have z := a.scales.value u c g
  dsimp only [χ,S] at f l' e
  have pay := a.work
  unfold toll area data at *
  linarith only [m,l',f,e,z,pay]

end Room

end
end DiamondDimerizationEntropy.Localize
