module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalReplace.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowMean

/-! A scalar trial is inserted below a fixed top into a slow
x-independent current. The correction is the accumulated transverse
difference of the cutoff times the jump of the tangential current. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N M T t : ℕ} {U : Flow (ZMod M)} {V : Flow (ZMod N)} {χ : ZMod M → ℝ}
  {σ : ℕ → Bool} {B δ ε r : ℝ}

def correct (U : Flow (ZMod M)) (V : Flow (ZMod N)) (χ : ZMod M → ℝ)
    (t k : ℕ) (p : Rect N M) :=
  ∑ i ∈ Ico k t, diff 1 χ p.2 * (V.q i p.1 - U.q i (p.2-1))

def insertFlow (U : Flow (ZMod M)) (V : Flow (ZMod N))
    (χ : ZMod M → ℝ) (t : ℕ) (B : ℝ) : Flow (Rect N M) where
  b k p := if k ≤ t then (1-χ p.2)*U.b k p.2 + χ p.2*(V.b k p.1 + (U.b t p.2-B)) +
    correct U V χ t k p else U.b k p.2
  j k p := if k < t then (1-χ p.2)*U.j k p.2 + χ p.2*V.j k p.1 else U.j k p.2
  q k p := if k < t then (1-χ p.2)*U.q k p.2 + χ p.2*V.q k p.1 else U.q k p.2

theorem correct_step {k : ℕ} (h : k < t) (U : Flow (ZMod M)) (V : Flow (ZMod N))
    (χ : ZMod M → ℝ) (p : Rect N M) :
    correct U V χ t k p = diff 1 χ p.2*(V.q k p.1-U.q k (p.2-1)) +
      correct U V χ t (k+1) p := by
  unfold correct
  rw [sum_eq_sum_Ico_succ_bot h]

theorem insert_top (tp : ∀ x, V.b t x = B) {k : ℕ} (h : t ≤ k)
    (U : Flow (ZMod M)) (χ : ZMod M → ℝ) (p : Rect N M) :
    (insertFlow U V χ t B).b k p = U.b k p.2 := by
  rcases h.eq_or_lt with rfl|l
  · simp [insertFlow,correct,tp]
    ring
  simp only [insertFlow,ite_eq_right l.not_ge]

theorem insert_tail {k : ℕ} (h : t ≤ k) (U : Flow (ZMod M)) (V : Flow (ZMod N))
    (χ : ZMod M → ℝ) (B : ℝ) (σ : ℕ → Bool) (p : Rect N M) :
    (insertFlow U V χ t B).row σ k p = U.row σ k p.2 := by
  simp only [Flow.row,insertFlow,ite_eq_right h.not_gt,ite_eq_right (show ¬ k+1 ≤ t by omega)]

theorem insert_div (a : U.Div 0 1 1 T) (v : V.Div 1 0 1 t) (tp : ∀ x, V.b t x = B)
    (χ : ZMod M → ℝ) :
    (insertFlow U V χ t B).Div (east N M) (north N M) 1 T := by
  intro k hk p
  rcases lt_or_ge k t with h|h
  · have e := a k hk p.2
    have l := v k h p.1
    simp only [diff,sub_zero,sub_self,zero_add,add_zero,one_mul] at e l
    simp only [insertFlow,ite_eq_left h.le,ite_eq_left h,ite_eq_left (show k+1 ≤ t from h),
      correct_step h,e,l,diff,east,north,Prod.fst_sub,Prod.snd_sub,sub_zero]
    ring
  rw [insert_top tp h,insert_top tp (h.trans (Nat.le_succ k))]
  simpa only [insertFlow,ite_eq_right h.not_gt,diff,east,north,Prod.fst_sub,Prod.snd_sub]
    using a k hk p.2

end
end DiamondDimerizationEntropy.Localize
