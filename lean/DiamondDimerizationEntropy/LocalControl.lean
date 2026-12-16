module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalControl.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalRelative

/-! A sufficiently strong penalty on the slow trace localizes the other stack. One extracted scalar field then compares with every strict trial on the first stack. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L] {w : ZMod (L*N) → ℝ}
  {B D α δ : ℝ} {b : Space L N → ℝ} {q : Penalty (ZMod N)}
variable {σ τ : ℕ → Bool} {H t T : ℕ} {r g ε : ℝ}
  {U : Flow (Space L N)} {f : Space L N → ℝ}

def Compares (q : Penalty (ZMod N)) (σ τ : ℕ → Bool) (t : ℕ) (B g r ε : ℝ) :=
  ∃ Z, Scalar τ t B Z ∧ ∀ V, Trial σ t B r V →
    score q Z τ t B g ≤ score q V σ t B g + ε

def Controls (a : Region w) (z : Tiled N w) (ha : 0 ≤ α)
    (q : Penalty (ZMod N)) (σ τ : ℕ → Bool) (T t : ℕ) (B g r ε : ℝ)
    (f : Space L N → ℝ) (U : Flow (Space L N)) :=
  ∀ V, Trial σ t B r V →
    optimum N (X L N) (Y L N) τ T f ≤
      net N U τ T f - (both a z B ha q).cost (U.b 0) +
        area w*(score q V σ t B g + ε)

theorem controls_deviation {a : Region w} {z : Tiled N w} {ha : 0 ≤ α}
    (h : Controls a z ha q σ τ T t B g r ε f U)
    (u : Sealed (X L N) (Y L N) 1 τ T U) (hb : Interior B g r) (k : Tame q D)
    (p : 0 < α) (hd : 0 < δ) (big : D+ε ≤ α*δ^2) :
    deviation w (coarse (U.b 0)) B ≤ area w * δ := by
  have l := h _ (hb.trial N σ t)
  rw [score_flat] at l
  have b := (k.cost (fun _ => B) (fun _ => hb.bound.trans (by norm_num))).2
  have v := (k.cost (across w (U.b 0)) (a.bound u.base)).1
  have c : α * (pin a z B).cost (U.b 0) ≤ area w * (D+ε) := by
    change _ ≤ _ - (α * (pin a z B).cost (U.b 0) + area w * q.cost (across w (U.b 0))) + _ at l
    linarith only [l,u.le_optimum N f,mul_nonneg a.pos.le v,mul_le_mul_of_nonneg_left b a.pos.le]
  have d : (pin a z B).cost (U.b 0) ≤ area w * δ^2 := by
    apply (mul_le_mul_iff_right₀ p).mp
    exact c.trans ((mul_le_mul_of_nonneg_left big a.pos.le).trans_eq (by ring))
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [pin_controls a z B (U.b 0) δ,d]

variable {A : ℕ} [NeZero A] {w' : ZMod (A^11*N) → ℝ} {K c : ℝ}
  {U' : Flow (Space (A^11) N)}

theorem Room.compares (a : Room A H N r K c g δ w') {z : Tiled N w'} {ha : 0 ≤ α}
    (h : Controls a.region z ha q σ τ T (H*N) B g r ε (data (A^11) N (A^9) c g) U')
    (u : Sealed (X (A^11) N) (Y (A^11) N) 1 τ T U') (hb : Interior B g r) (k : Tame q D)
    (height : H*N ≤ T) (e : 5*δ ≤ r^2) (p : 0 < α) (big : D+ε ≤ α*δ^2) :
    Compares q σ τ (H*N) B g r (ε + chargeOut H g r K δ D) := by
  have d := controls_deviation h u hb k p a.pos big
  obtain ⟨Z,o,l⟩ := a.outgoing u height hb d z ha k e
  refine ⟨Z,o,fun V v => ?_⟩
  apply (mul_le_mul_iff_right₀ a.region.pos).mp
  linarith only [h V v,l]

end
end DiamondDimerizationEntropy.Localize
