module

public import DiamondDimerizationEntropy.CubeTiling
public import DiamondDimerizationEntropy.ChartRegion
public import Mathlib.Algebra.Ring.Fin

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting ClosedIce CayleyCut
open scoped Fin.CommRing
abbrev World (m n : ℕ) := Fin (A m n) × Layer m n
abbrev orbit (m n : ℕ) := stack (shift m n) n (2*m)
abbrev Sample (m n : ℕ) := Full (orbit m n)

def offset (m n : ℕ) : Fin 4 → World m n :=
  ![(1,0,0),(0,0,0),(0,1,0),(0,0,1)]

theorem bound3 (m : ℕ) (hn : 2 ≤ n) : 3*W m ≤ A m n :=
  Nat.mul_le_mul_right _ (show 3 ≤ n+1 by omega)

theorem fin_inject {d x y : ℕ} [NeZero d] (hx : x < d) (hy : y < d)
    (h : (x : Fin d) = (y : Fin d)) : x = y := by
  have f := congrArg (ZMod.finEquiv d) h
  rw [map_natCast,map_natCast] at f
  exact (ZMod.val_natCast_of_lt hx).symm.trans
    ((congrArg ZMod.val f).trans (ZMod.val_natCast_of_lt hy))

theorem mod_inject {d : ℕ} [NeZero d] {x y : ℕ} (hx : x < d) (hy : y < d)
    (h : (x : ZMod d) = (y : ZMod d)) : x = y :=
  (ZMod.val_natCast_of_lt hx).symm.trans
    ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt hy))

theorem simple (m : ℕ) (hn : 2 ≤ n) : Simple (orbit m n) (offset m n) where
  distinct := by
    have b := bound3 m hn
    have p : 1 < A m n := by unfold W at b; omega
    have z : (1 : Fin (A m n)) ≠ 0 :=
      fun eq => Nat.one_ne_zero (fin_inject p (Nat.zero_lt_of_lt p) (by simpa using eq))
    have t : (1 : ZMod (A m n)) ≠ 0 :=
      fun eq => Nat.one_ne_zero (mod_inject p (Nat.zero_lt_of_lt p) (by simpa using eq))
    intro i j
    fin_cases i <;> fin_cases j <;> simp [offset,z,t,Ne.symm t,Ne.symm z]
  zero := ⟨1,rfl⟩
  route := by
    rintro ⟨z,p⟩ k
    cases k using Fin.cases with
    | zero =>
      rw [orbit,rise_stack,finRotate_apply]
      exact Prod.ext (Prod.ext rfl (add_zero _).symm) rfl
    | succ j =>
      rw [orbit,cross_stack]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · fin_cases j <;> exact (add_zero _).symm
      · fin_cases j <;> rfl

variable {d : ℕ}

def move (m n : ℕ) (x y z : ℕ) : World m n := (↑z,↑x,↑y)

def box (b : World m n) (h : W d ≤ A m n) : Chart (orbit m n) d where
  atPt x y z := b + move m n x.val y.val z.val
  inj := by
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ eq
    have e := add_left_cancel eq
    exact Prod.ext (Fin.ext (mod_inject (x.isLt.trans_le h) (u.isLt.trans_le h)
      (congrArg (fun i : World m n => i.2.1) e))) (Prod.ext
        (Fin.ext (mod_inject (y.isLt.trans_le h) (v.isLt.trans_le h)
          (congrArg (fun i : World m n => i.2.2) e)))
        (Fin.ext (fin_inject (z.isLt.trans_le h) (w.isLt.trans_le h) (congrArg Prod.fst e))))
  stay x y z := by
    rw [show link 0 = (0:Fin 3).succ by rfl,orbit,cross_stack]
    simp [flat]; rfl
  east x y z := by
    rw [show link 1 = (1:Fin 3).succ by rfl,orbit,cross_stack]
    simp [shift,dirs,TorusGeometry.positive,TorusGeometry.step,move,add_assoc]; rfl
  north x y z := by
    rw [show link 2 = (2:Fin 3).succ by rfl,orbit,cross_stack]
    simp [shift,dirs,TorusGeometry.positive,TorusGeometry.step,move,add_assoc]; rfl
  up x y z := by
    rw [show link 3 = 0 by rfl,orbit,rise_stack,finRotate_apply]
    simp [move,add_assoc]; rfl

end
end DiamondDimerizationEntropy.CubicWindow
