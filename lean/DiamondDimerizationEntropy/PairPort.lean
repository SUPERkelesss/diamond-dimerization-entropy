module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairPort.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset

abbrev Row := Fin 4 → Bool

def total (x : Row) : ℕ := ∑ i, (x i).toNat

def active (x y : Row) : Row := fun i => xor (x i) (y i)

def valid (s : Row) (d : Fin 3) : Prop :=
  total s = 4 ∨ ((total s = 0 ∨ total s = 2) ∧ d < 2)

instance (s : Row) (d : Fin 3) : Decidable (valid s d) := by
  unfold valid
  infer_instance

def mate (s : Row) (d : Fin 3) (i : Fin 4) : Fin 4 :=
  if s i then
    if total s = 4 then
      match d with
      | 0 => ![1,0,3,2] i
      | 1 => ![2,3,0,1] i
      | 2 => ![3,2,1,0] i
    else if i ≠ 0 ∧ s 0 then 0
    else if i ≠ 1 ∧ s 1 then 1
    else if i ≠ 2 ∧ s 2 then 2
    else 3
  else i

theorem valid_mate {s : Row} {d : Fin 3} (h : valid s d) :
    Function.Involutive (mate s d) ∧ (∀ i, mate s d i ≠ i ↔ s i = true) := by
  revert s d
  unfold Function.Involutive
  decide +kernel

def compatible (x y : Row) (d : Fin 3) : Prop :=
  valid (active x y) d ∧ ∀ i, active x y i = true → x (mate (active x y) d i) ≠ x i

instance (x y : Row) (d : Fin 3) : Decidable (compatible x y d) := by
  unfold compatible
  infer_instance

set_option maxHeartbeats 1000000 in
theorem two_labels (x y : Row) (hx : total x = 1) (hy : total y = 1) :
    (univ.filter (compatible x y)).card = 2 := by
  revert x y
  decide +kernel

end DiamondDimerizationEntropy.PairGraph
