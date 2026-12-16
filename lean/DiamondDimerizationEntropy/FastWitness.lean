module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastWitness.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastImprove
public import DiamondDimerizationEntropy.SwitchSurface
public import DiamondDimerizationEntropy.FastResponse

/-! A one-sided response bound and near optimality for the same field, for any tame penalty. No uniqueness or differentiability assumption on the finite optimizers is needed. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

structure Witness (q : Penalty (ZMod N)) (H m : ℕ) (B g : ℝ) (V : Flow (ZMod N)) : Prop where
  field : Scalar up (H*N) B V
  test : response V m B ≤ (|DiamondBackground.rho B g|+3*g)/2
  near : ∀ P, Scalar up (H*N) B P →
    score q V up (H*N) B g ≤ score q P up (H*N) B g + (3*g+3*g^2)

theorem witness (a : Interior B g h) (k : Tame q D) (hg : 0 < g)
    (cap : CanSeal N H g D (g^2)) (hr : 0 ≤ r) (l : r ≤ h) (small : D*(2*(r/h)) ≤ g^2)
    (e : m ≤ N) (p : 0 < H) (c : Compares q up (down m) (H*N) B g r (g^2)) :
    ∃ Z, Witness q H m B g Z := by
  obtain ⟨V,v,d⟩ := c
  have compare (P) (u : Scalar up (H*N) B P) :
      score q V (down m) (H*N) B g ≤ score q P up (H*N) B g + 3*g^2 := by
    obtain ⟨W,w,b⟩ := improve a k cap hr l small u
    linarith only [b,d W w]
  have y := e.trans (Nat.le_mul_of_pos_left N p)
  refine ⟨_,rectified v,sign_test v a.bound hg e y (compare _ (rectified v)),fun P f => ?_⟩
  linarith only [compare P f,flip_bound v a hg.le e y q]

theorem stretch_down {d : ℕ} (l : width d ∣ m) :
    stretch d (down (m/width d)) = down m := by
  funext k
  have e : k/width d < m/width d ↔ k < m := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _),Nat.div_mul_cancel l]
  simp only [stretch,down,e]

variable {A T d : ℕ} [NeZero A] {K α ι c ζ η C : ℝ}
  {w : ZMod (A^11*N) → ℝ} {U : Flow (Space (A^11) N)}

theorem localized (pl : Plan H g D (g^2) r K δ α ι)
    (a : Room A H N r K c g ι w) {hz : 0 ≤ ζ}
    (ref : reference (A^11) N (A^9) T d up c g ζ hz U)
    (rule : Switches N (X (A^11) N) (Y (A^11) N) T C η)
    (budget : capacity A c g α D ≤ C) (big : H*N ≤ T)
    (hb : Interior B g h) (good : deviation w (coarse (U.b 0)) B ≤ area w*ι)
    (z : Tiled N w) (p : Tame q D)
    (err : ζ+2*η ≤ area w*(g^2/4)) (hg : 0 < g)
    (cap : CanSeal N H g D (g^2)) (l : r ≤ h) (small : D*(2*(r/h)) ≤ g^2)
    (e : m ≤ N) (pos : 0 < H) (dv : width d ∣ m) :
    ∃ Z, Witness q H m B g Z := by
  have b : Interior B g r := ⟨hb.margin.trans (sub_le_sub_left l _),pl.pos,pl.small,hb.rho⟩
  have u : SamePrice N (X (A^11) N) (Y (A^11) N)
      (stretch d (down (m/width d))) (stretch d up) T C η := by
    rw [stretch_down dv]
    exact fun h => (abs_sub_comm _ _).trans_le (rule m e h)
  have t := pl.localize a ref u budget big b good z p err
  rw [stretch_down dv] at t
  exact witness hb p hg cap pl.pos.le l small e pos t

end
end DiamondDimerizationEntropy.Fast
