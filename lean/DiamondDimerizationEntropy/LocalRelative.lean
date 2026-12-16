module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalRelative.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalExcess

/-! Comparing with the exact constrained background makes the localization costs relative. Incoming and outgoing estimates apply to the same surface penalties. -/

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

structure Interior (B g r : ℝ) : Prop where
  margin : |B| ≤ 1/4-r
  pos : 0 < r
  small : r ≤ 1/10
  rho : ∀ s, |DiamondBackground.rho B (orient s g)| < 1/20

theorem Interior.bound (a : Interior B g r) : |B| ≤ 1/4 :=
  a.margin.trans (sub_le_self _ a.pos.le)

theorem Interior.trial (a : Interior B g r) (N : ℕ) (σ : ℕ → Bool) (t : ℕ) :
    Trial σ t B r (flat N σ B g) := flat_trial a.margin a.pos.le a.small a.rho N σ t

def tax (H : ℕ) (g r K δ : ℝ) := toll H g r K δ + 2*r*bill H g
def chargeIn (H : ℕ) (g r K δ α D : ℝ) := tax H g r K δ + (2*α+D)*miss K δ
def chargeOut (H : ℕ) (g r K δ D : ℝ) := tax H g r K δ + D*(2*r+2*δ)

namespace Room
variable (a : Room A H N r K c g δ w)
  (u : Sealed (X (A^11) N) (Y (A^11) N) 1 σ T U)
  (h : H*N ≤ T) (hb : Interior B g r)
  (good : deviation w (coarse (U.b 0)) B ≤ area w*δ)
  (z : Tiled N w) (ha : 0 ≤ α) (k : Tame q D) (e : 5*δ ≤ r^2)
include a u h hb good e

theorem relative (v : Trial σ (H*N) B r V) :
    ∃ W Z, Sealed (X (A^11) N) (Y (A^11) N) 1 σ T W ∧ Scalar σ (H*N) B Z ∧
      tracks w (W.b 0) (V.b 0) (miss K δ) ∧
      (∀ x, |Z.b 0 x - across w (U.b 0) x| ≤ 2*r+2*δ) ∧
      net N U σ T (data (A^11) N (A^9) c g) + area w * excess Z σ (H*N) B g ≤
        net N W σ T (data (A^11) N (A^9) c g) +
          area w*(excess V σ (H*N) B g + tax H g r K δ) := by
  obtain ⟨W,o,y,l⟩ := a.exchange u h (hb.bound.trans (by norm_num)) good v
  obtain ⟨Z,d,t,p⟩ := a.extract u h hb.margin good e
  refine ⟨W,Z,o,d,y,t,?_⟩
  unfold excess tax
  linarith only [l,p]

include z ha k
theorem incoming (v : Trial σ (H*N) B r V) :
    ∃ W, Sealed (X (A^11) N) (Y (A^11) N) 1 σ T W ∧
      net N U σ T (data (A^11) N (A^9) c g) ≤
        net N W σ T (data (A^11) N (A^9) c g) - (both a.region z B ha q).cost (W.b 0) +
          area w*(score q V σ (H*N) B g + chargeIn H g r K δ α D) := by
  obtain ⟨W,Z,o,d,y,_,l⟩ := a.relative u h hb good e v
  have p := both_small a.region z hb.bound ha k o.base v.mean y
  refine ⟨W,o,?_⟩
  unfold score chargeIn
  linarith only [l,p,mul_nonneg a.region.pos.le (d.nonneg g)]

theorem outgoing :
    ∃ Z, Scalar σ (H*N) B Z ∧
      net N U σ T (data (A^11) N (A^9) c g) - (both a.region z B ha q).cost (U.b 0) +
        area w*score q Z σ (H*N) B g ≤
      optimum N (X (A^11) N) (Y (A^11) N) σ T (data (A^11) N (A^9) c g) +
        area w*chargeOut H g r K δ D := by
  obtain ⟨W,Z,o,d,_,t,l⟩ := a.relative u h hb good e (hb.trial N σ (H*N))
  have eq : excess (flat N σ B g) σ (H*N) B g = 0 := by rw [excess,flat_cost,sub_self]
  rw [eq,zero_add] at l
  have p := k.close d.free.base t
  have b := mul_nonneg ha (pin_nn a.region z B (U.b 0))
  refine ⟨Z,d,?_⟩
  simp only [both,Penalty.plus,Penalty.times,lift,score,chargeOut]
  linarith only [l,b,mul_le_mul_of_nonneg_left p a.region.pos.le,
    o.le_optimum N (data (A^11) N (A^9) c g)]

end Room

end
end DiamondDimerizationEntropy.Localize
