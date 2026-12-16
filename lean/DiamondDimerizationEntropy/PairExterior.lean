module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairExterior.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairVertical
public import DiamondDimerizationEntropy.PairSky
public import DiamondDimerizationEntropy.DartFuture
public import DiamondDimerizationEntropy.DartReturn

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Trail
noncomputable section
variable (D : Finset Cell) {q p : Double} {d a : Labels}
  (r : Routing diamond D q d) (s : Routing diamond D p a)

def Outside (r : Routing diamond D q d) (s : Routing diamond D p a) (k : ℤ) :=
  ∀ x, sky k x → turn diamond D r x = turn diamond D s x ∧ rise q x = rise p x

theorem outside {k : ℤ} (eq : ∀ e : Wire, k ≤ e.1.2.2 → q e = p e)
    (labels : ∀ v, row diamond q v = row diamond p v → d v = a v) :
    Outside D r s k := by
  intro x hx
  let v := endAt diamond x.2 x.1
  have roweq : row diamond q v = row diamond p v :=
    funext fun i => eq _ (sky_socket hx i)
  have u := labels _ roweq
  have e : q x.1 = p x.1 := by
    simpa only [v,row,Function.comp_apply,socket_end] using congrFun roweq x.1.2
  refine ⟨?_,by simp only [rise,e]⟩
  change advance diamond D q d x = advance diamond D p a x
  unfold v at *
  simp only [advance,arc,roweq,u]

def defect (r : Routing diamond D q d) (n : ℕ) (x : Cell) :=
  |smooth (turn diamond D r) (rise q) n (((turn diamond D r)^n) (upDart x)) -
    flux diamond D r n (x,3)|

theorem escape_le {x : Cell} {n : ℕ}
    (e : Outside D r s x.2.2)
    (f : ∀ j < 2*n, ¬Hit (turn diamond D r) (sky x.2.2) (upDart x) j) :
    flux diamond D r n (x,3) - flux diamond D s n (x,3) ≤
      defect D r n x + defect D s n x := by
  have high (j : ℕ) (hj : j < 2*n) :
      sky x.2.2 (((turn diamond D r)^j) (upDart x)) := by
    induction j using Nat.strong_induction_on with
    | ind j ih => exact of_not_not fun h => f j hj ⟨fun i hi => ih i hi (by omega),h⟩
  have same (j : ℕ) (hj : j < 2*n) :
      ((turn diamond D r)^j) (upDart x) = ((turn diamond D s)^j) (upDart x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        (e _ (high j (by omega))).1, ih (by omega)]
  have w := future (turn diamond D r) (turn diamond D s) (rise q) (rise p) n
    (upDart x) (fun j hj => ⟨same j hj,
      ((e _ (high j hj)).2.trans (congrArg (rise p) (same j hj)))⟩)
  unfold defect
  rw [w]
  exact (sub_le_iff_le_add'.mpr (by
    have l := neg_le_abs (smooth (turn diamond D s) (rise p) n
      (((turn diamond D s)^n) (upDart x)) - flux diamond D r n (x,3))
    have u := le_abs_self (smooth (turn diamond D s) (rise p) n
      (((turn diamond D s)^n) (upDart x)) - flux diamond D s n (x,3))
    linarith only [l,u]))

theorem early_le {x y : Cell} {t n L : ℕ} (hn : 0 < n) (ht : t ≤ L)
    (same : rev (((turn diamond D r)^t) (upDart x)) = upDart y) :
    |flux diamond D r n (x,3) + flux diamond D r n (y,3)| ≤ 2*L/(n:ℝ) := by
  have v := smooth_step (turn diamond D r) (rise q) (rise_bound q) hn t (upDart x)
  have hy : ((turn diamond D r)^t) (upDart x) = ((y,3),false) :=
    (rev_rev _).symm.trans (congrArg rev same)
  rw [hy,flux_rev] at v
  change |-flux diamond D r n (y,3)-flux diamond D r n (x,3)| ≤ _ at v
  rw [show -flux diamond D r n (y,3)-flux diamond D r n (x,3) =
    -(flux diamond D r n (x,3)+flux diamond D r n (y,3)) by ring,abs_neg] at v
  exact v.trans (by gcongr)

end

end DiamondDimerizationEntropy.PairGraph
