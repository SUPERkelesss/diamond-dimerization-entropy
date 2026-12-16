module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairVertical.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairDart
public import DiamondDimerizationEntropy.DartKernel
public import DiamondDimerizationEntropy.DartEnergy

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail Finset
noncomputable section

def rise (q : Double) (x : Dart) : ℝ :=
  if q x.1 = 1 ∧ x.1.2 = 3 then if x.2 then 1 else -1 else 0

theorem rise_bound (q : Double) (x : Dart) : |rise q x| ≤ 1 := by
  unfold rise
  split_ifs <;> simp

theorem rise_rev (q : Double) (x : Dart) : rise q (rev x) = -rise q x := by
  rcases x with ⟨e,_|_⟩ <;> simp only [rise,rev] <;> split_ifs <;> simp_all

variable (σ : Stack) (D : Finset Cell) {q : Double} {d : Labels}

def flux (r : Routing σ D q d) (n : ℕ) (e : Wire) : ℝ :=
  smooth (turn σ D r) (rise q) n (e,true)

variable (r : Routing σ D q d)
include r

theorem flux_bound (n : ℕ) (e : Wire) : |flux σ D r n e| ≤ 1 :=
  blur_bound (turn σ D r) (rise q) (rise_bound q) n (e,true)

theorem flux_off (n : ℕ) (e : Wire) (h : q e ≠ 1) : flux σ D r n e = 0 := by
  let T := turn σ D r
  have active (j : ℕ) (x : Dart) : q ((T^j) x).1 = 1 ↔ q x.1 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (turn_active σ D r _).trans ih
  have off (i j : ℕ) : rise q ((T^j) ((T⁻¹^i) (e,true))) = 0 := by
    have hi := active i ((T⁻¹^i) (e,true))
    rw [show (T^i) ((T⁻¹^i) (e,true)) = (e,true) by simp [inv_pow]] at hi
    have hn := ((active j _).trans hi.symm).not.mpr h
    exact ite_eq_right (fun ha => hn ha.1)
  change smooth T (rise q) n (e,true) = 0
  simp only [smooth,avg,off,sum_const_zero,zero_div]

theorem flux_rev (n : ℕ) (e : Wire) :
    smooth (turn σ D r) (rise q) n (e,false) = -flux σ D r n e :=
  blur_rev (turn σ D r) (rise q) rev (reverse_turn σ D r) (rise_rev q) n (e,true)

end
end DiamondDimerizationEntropy.PairGraph
