module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshDeposit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshRefine

/-! Assemble the inverse lift on the raw sheets, including both
incidences of every edge and the free bottom row. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (Tilt domain)
noncomputable section

variable {G : Type} [AddCommGroup G] (x y : G)
namespace Flow
variable (U : Flow G) (σ : ℕ → Bool)

def receive (k : ℕ) (p : G) : Tilt :=
  let a := U.rebuild x y σ k
  ![a (p-jump x y (σ k) 0) 0,a (p-jump x y (σ k) 1) 1,
    a (p-jump x y (σ k) 2) 2,1/4 + pair x (U.b k) p]

def deposit : Rows := fun k p b =>
  if b then U.receive x y σ k (coord x y σ k p)
  else U.rebuild x y σ k (coord x y σ (k+1) p)

theorem receive_h (k : ℕ) (p : G) (i : Fin 3) :
    U.receive x y σ k p i.castSucc =
      U.rebuild x y σ k (p-jump x y (σ k) i) i.castSucc := by fin_cases i <;> rfl

theorem deposit_h (k : ℕ) (p : Raw) (i : Fin 3) :
    U.deposit x y σ k p false i.castSucc =
      U.deposit x y σ k (p+hop (σ k) i) true i.castSucc := by
  simp only [deposit,Bool.false_eq_true,ite_false,ite_true,receive_h,coord_edge,add_sub_cancel_right]

theorem deposit_v (k : ℕ) (p : Raw) :
    U.deposit x y σ k p false 3 = U.deposit x y σ (k+1) p true 3 := by
  simp [deposit,rebuild,make,marks,receive]

theorem deposit_b (p : Raw) :
    bottom (U.deposit x y σ) p = pair x (U.b 0) (proj x y p) := by
  simp [bottom,deposit,receive]

variable {x y U} {H P : ℕ}

theorem deposit_cycle (U : Flow G) (c : Chart x y P) (k : ℕ) :
    Cycle P (U.deposit x y σ k) := by
  intro v p
  funext b
  simp only [deposit,c.cycle σ k v p,c.cycle σ (k+1) v p]

theorem Div.deposit_sum (h : U.Div x y 1 H) {k : ℕ} (hk : k < H) (p : Raw) (b : Bool) :
    ∑ j, U.deposit x y σ k p b j = 1 := by
  cases b
  · exact make_sum _ _ _ _ _ _ _
  let z := coord x y σ k p
  have e := h.rebuild_down σ hk z
  rw [down_eq] at e
  change ∑ j, U.receive x y σ k z j = 1
  rw [Fin.sum_univ_four]
  simp only [receive,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  linarith only [e]

theorem idle (x y : G) (U : Flow G) (σ : ℕ → Bool) {k : ℕ}
    (hb : ∀ p, U.b k p = 0) (hb' : ∀ p, U.b (k+1) p = 0)
    (hj : ∀ p, U.j k p = 0) (hq : ∀ p, U.q k p = 0)
    (p : Raw) (b j) : U.deposit x y σ k p b j = 1/4 := by
  have e (z) : U.rebuild x y σ k z = fun _ => 1/4 := by
    cases t : σ k <;> simp [rebuild,t,make,pair,unlat,hb',hj,hq]
  cases b <;> fin_cases j <;> simp [deposit,receive,e,pair,hb]

end Flow

def paint (σ : ℕ → Bool) (d T : ℕ) (U : Flow G) :=
  (U.refineFlow x y d T).deposit x y (stretch d σ)

variable {x y} {σ : ℕ → Bool} {d T : ℕ} {U : Flow G}

theorem Sealed.paint_top (a : Sealed x y (width d) σ T U) {k : ℕ}
    (hk : T*width d ≤ k) (p b j) :
    paint x y σ d T U k p b j = 1/4 := by
  refine Flow.idle _ _ _ _ (k := k) ?_ ?_ ?_ ?_ _ _ _
  all_goals simp [Flow.refineFlow,a.top,not_lt.mpr hk,not_lt.mpr (by omega : T*width d ≤ k+1)]

theorem Sealed.paint_bottom (h : Sealed x y (width d) σ T U) (p : Raw) :
    bottom (paint x y σ d T U) p = pair x (U.b 0) (proj x y p) := by
  have t : (U.refineFlow x y d T).b 0 = U.b 0 :=
    funext fun z => by simpa only [zero_mul] using h.trace (Nat.zero_le T) z
  rw [paint,Flow.deposit_b,t]

end
end DiamondDimerizationEntropy.Mesh
