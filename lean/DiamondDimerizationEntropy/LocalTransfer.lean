module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalTransfer.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalControl
public import DiamondDimerizationEntropy.SwitchTrace

/-! Equality of the surface prices transfers the two penalties together. All comparisons hold for the same maximizer on the target stack. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {A N H T : ℕ} [NeZero A] [NeZero N] {σ : ℕ → Bool}
  {U : Flow (Space (A^11) N)} {V : Flow (ZMod N)}
  {w : ZMod (A^11*N) → ℝ} {r c g K B : ℝ} {δ : ℝ}
variable {α D : ℝ} {q : Penalty (ZMod N)}
variable {τ : ℕ → Bool} {d : ℕ} {C η ζ ε : ℝ}

def capacity (A : ℕ) (c g α D : ℝ) :=
  2*(↑(A^11)*(|c|+|g|)) + (α*8+8*D)

theorem data_cap (a : Region w) (z : Tiled N w) (hb : |B| ≤ 1/4) (ha : 0 ≤ α)
    (k : Tame q D) {b : Space (A^11) N → ℝ} (h : half b)
    (p : capacity A c g α D ≤ C) :
    Budget N (X (A^11) N) (Y (A^11) N) C
      (data (A^11) N (A^9) c g - (both a z B ha q).grad b) := by
  have u := (both_budget a z hb ha k h).scale (-1)
  norm_num at u
  have y := (data_budget (L := A^11) (N := N) (pow_pos (NeZero.pos A) 9) c g).add u
  exact y.mono p

theorem Room.transfer (a : Room A H N r K c g δ w) {hz : 0 ≤ ζ}
    (reference' : reference (A^11) N (A^9) T d σ c g ζ hz U)
    (rules' : SamePrice N (X (A^11) N) (Y (A^11) N) (stretch d τ) (stretch d σ) T C η)
    (budget : capacity A c g α D ≤ C)
    (h : H*N ≤ T) (hb : Interior B g r)
    (good : deviation w (coarse (U.b 0)) B ≤ area w*δ)
    (z : Tiled N w) (ha : 0 ≤ α) (k : Tame q D) (e : 5*δ ≤ r^2)
    (err : ζ + 2*η ≤ area w*(ε - chargeIn H g r K δ α D)) :
    ∃ W, Sealed (X (A^11) N) (Y (A^11) N) 1 (stretch d τ) T W ∧
      Controls a.region z ha q (stretch d σ) (stretch d τ) T (H*N) B g r ε
        (data (A^11) N (A^9) c g) W := by
  let f := data (A^11) N (A^9) c g
  let π := both a.region z B ha q
  obtain ⟨W,u⟩ := maximize N (X (A^11) N) (Y (A^11) N) (stretch d τ) T f π.cont
  have s : 2*(↑(A^11)*(|c|+|g|)) ≤ C :=
    le_trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg ha (by norm_num))
      (mul_nonneg (by norm_num) k.nn))) budget
  have y := (data_budget (L := A^11) (N := N) (pow_pos (NeZero.pos A) 9) c g).mono s
  have diff := (abs_sub_le_iff.mp (rules' y)).1
  refine ⟨W,u.1,fun V v => ?_⟩
  obtain ⟨P,p,b⟩ := a.incoming reference'.1 h hb good z ha k e v
  have pay := rules'.transfer (q := π) u (data_cap a.region z hb.bound ha k u.1.base budget) p
  dsimp only [π,f] at pay
  linarith only [diff,reference'.bound,b,pay,err]

end
end DiamondDimerizationEntropy.Localize
