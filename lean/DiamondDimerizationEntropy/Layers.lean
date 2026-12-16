module

/- Adapted from ice-residual-entropy/lean/IceEntropy/Layers.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ClosedIce
public import DiamondDimerizationEntropy.TracePaths
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Dimer sheets with arbitrary finite transverse slots. Port 0 in each
four-tuple is vertical. The other three are numbered by Fin 3. For
a positive sheet the routings are identity and the two axial shifts.
A negative sheet inverts each permutation.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Layers
open ColorVertex ClosedIce TracePaths Finset
noncomputable section

abbrev Mask (Q : Type*) := Q → Bool
abbrev Labels (Q : Type*) := Q → Fin 3 → Bool
abbrev Offsets (Q : Type*) := Fin 3 → Equiv.Perm Q

variable {Q I : Type*}

def reverse (d : Offsets Q) : Offsets Q := fun i => (d i).symm

def cross (d : Offsets Q) : Equiv.Perm (Labels Q) where
  toFun a p i := a ((d i).symm p) i
  invFun a p i := a (d i p) i
  left_inv a := by funext p i; simp
  right_inv a := by funext p i; simp

def bundle (m : Mask Q) (a : Labels Q) (p : Q) : Ports := Fin.cons (m p) (a p)

@[simp] theorem bundle_zero (m : Mask Q) (a : Labels Q) (p : Q) :
    bundle m a p 0 = m p := by simp [bundle]

@[simp] theorem bundle_succ (m : Mask Q) (a : Labels Q) (p : Q) (i : Fin 3) :
    bundle m a p i.succ = a p i := by simp [bundle]

def localWeight [Fintype Q] (F : Ports → ℝ) (d : Offsets Q)
    (u v : Mask Q) (a : Labels Q) : ℝ :=
  weight F (bundle u (cross d a)) * weight F (bundle v a)

theorem reversed [Fintype Q] [DecidableEq Q] (F : Ports → ℝ) (d : Offsets Q) :
    transfer (localWeight F (reverse d)) = (transfer (localWeight F d)).transpose := by
  ext u v
  simp only [transfer, Matrix.of_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp (cross d) (localWeight F (reverse d) u v)]
  apply Finset.sum_congr rfl
  intro a _
  have h : cross (reverse d) (cross d a) = a := (cross d).left_inv a
  simp only [localWeight,h,mul_comm]

/-- The layer permutation sends the top of a layer to the bottom of
the next layer. For a torus this is a cyclic shift. -/
def route (next : Equiv.Perm I) (d : I → Offsets Q) : Routing (I × Q) where
  toFun e := Fin.cases (((next e.1.1,e.1.2),0) : (I × Q) × Fin 4)
    (fun j => ((e.1.1,d e.1.1 j e.1.2),j.succ)) e.2
  invFun e := Fin.cases (((next.symm e.1.1,e.1.2),0) : (I × Q) × Fin 4)
    (fun j => ((e.1.1,(d e.1.1 j).symm e.1.2),j.succ)) e.2
  left_inv := by
    rintro ⟨⟨i,p⟩,k⟩
    cases k using Fin.cases <;> simp
  right_inv := by
    rintro ⟨⟨i,p⟩,k⟩
    cases k using Fin.cases <;> simp

/-- Store each vertical bit in the layer it enters. -/
def assignments (next : Equiv.Perm I) :
    ((I → Mask Q) × (I → Labels Q)) ≃ (I × Q → Ports) where
  toFun x p := bundle (x.1 (next p.1)) (x.2 p.1) p.2
  invFun y := (fun i p => y (next.symm i,p) 0, fun i p j => y (i,p) j.succ)
  left_inv x := by
    apply Prod.ext
    · funext i p; simp
    · funext i p j; simp
  right_inv y := by
    funext p k
    cases k using Fin.cases <;> simp

theorem at_bottom (next : Equiv.Perm I) (d : I → Offsets Q)
    (x : I → Mask Q) (a : I → Labels Q) (i : I) (p : Q) :
    send (route next d) (assignments next (x,a)) (i,p) =
      bundle (x i) (cross (d i) (a i)) p := by
  funext j
  rw [send_apply]
  cases j using Fin.cases <;> simp [route,assignments,cross]

variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

/-- Exact identity without any asymptotics or regularity of a stacking
word.  -/
theorem contraction (next : Equiv.Perm I) (d : I → Offsets Q) (F : Ports → ℝ) :
    partition (route next d) F =
      ∑ x : I → Mask Q, ∏ i, transfer (localWeight F (d i)) (x i) (x (next i)) := by
  unfold partition
  rw [← (assignments next).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [transfer, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [localWeight, ClosedIce.weight, Fintype.prod_prod_type, at_bottom, prod_mul_distrib]
  exact mul_comm _ _

end
end DiamondDimerizationEntropy.Layers
