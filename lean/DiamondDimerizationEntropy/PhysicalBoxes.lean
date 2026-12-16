module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PhysicalBoxes.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AxisTiling
public import DiamondDimerizationEntropy.TorusGeometry

/-!
A box with h repeats of a fixed stacking period. For cubic diamond the phase
type D is Unit. For hexagonal diamond it is Bool and the phase alternates.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.PhysicalBoxes
open Layers TorusGeometry AxisTiling
noncomputable section

structure Pattern (D : Type*) where
  step : Equiv.Perm D
  carry : D → Bool
  sign : D → Bool

variable {D : Type*}

abbrev Site (D : Type*) (a b h : ℕ) := (Fin h × D) × Q a b

abbrev Copies (u v w : ℕ) := (Fin w × Fin u × Fin v)

def next (P : Pattern D) (h : ℕ) : Equiv.Perm (Fin h × D) where
  toFun z := (if P.carry z.2 then finRotate h z.1 else z.1,P.step z.2)
  invFun z := (if P.carry (P.step.symm z.2) then (finRotate h).symm z.1 else z.1,
    P.step.symm z.2)
  left_inv := by
    rintro ⟨i,d⟩
    simp only [Equiv.symm_apply_apply]
    split <;> simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨i,d⟩
    simp only [Equiv.apply_symm_apply]
    split <;> simp only [Equiv.apply_symm_apply]

def offsets (P : Pattern D) (a b : ℕ) (d : D) : Offsets (Q a b) :=
  if P.sign d then positive a b else negative a b

def graph (P : Pattern D) (a b h : ℕ) : ClosedIce.Routing (Site D a b h) :=
  route (next P h) (fun z => offsets P a b z.2)

def ic : Pattern Unit where
  step := Equiv.refl _
  carry _ := true
  sign _ := true

def ih : Pattern Bool where
  step := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  carry s := s
  sign s := !s

variable (D : Type*) (u v w a b h : ℕ) [NeZero u] [NeZero v] [NeZero a] [NeZero b]

def divide : Site D (u*a) (v*b) (w*h) ≃ Copies u v w × Site D a b h where
  toFun z :=
    (((tiles w h z.1.1).1,(ztiles u a z.2.1).1,(ztiles v b z.2.2).1),
      ((tiles w h z.1.1).2,z.1.2),(ztiles u a z.2.1).2,(ztiles v b z.2.2).2)
  invFun z :=
    (((tiles w h).symm (z.1.1,z.2.1.1),z.2.1.2),
      (ztiles u a).symm (z.1.2.1,z.2.2.1),(ztiles v b).symm (z.1.2.2,z.2.2.2))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def Interior (x : Site D a b h) [NeZero h] : Prop :=
  x.1.1 ≠ AxisTiling.last h ∧ x.2.1 ≠ 0 ∧ x.2.1 ≠ zlast a ∧
    x.2.2 ≠ 0 ∧ x.2.2 ≠ zlast b

end
end DiamondDimerizationEntropy.PhysicalBoxes
