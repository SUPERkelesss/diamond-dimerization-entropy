module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TorusGeometry.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.Layers
public import Mathlib.Data.ZMod.Basic

/-! Transverse torus geometry and the symmetries of a single sheet. -/

@[expose] public section
namespace DiamondDimerizationEntropy.TorusGeometry

open Layers ColorVertex TracePaths
noncomputable section

theorem transfer_congr {P : Type*} [Fintype P] [DecidableEq P]
    (F : Ports → ℝ) (d d' : Offsets P) (e : Equiv.Perm P)
    (h : ∀ i p, e (d i p) = d' i (e p)) (u v : Mask P) :
    transfer (localWeight F d) (u ∘ e) (v ∘ e) = transfer (localWeight F d') u v := by
  let perm : Equiv.Perm (Labels P) :=
    ⟨fun a => a ∘ e, fun a => a ∘ e.symm, by intro a; funext p; simp,
      by intro a; funext p; simp⟩
  have hs (i : Fin 3) (p : P) : e ((d i).symm p) = (d' i).symm (e p) := by
    apply (d' i).injective
    rw [← h]
    simp
  simp only [transfer, Matrix.of_apply]
  rw [← Equiv.sum_comp perm (localWeight F d (u ∘ e) (v ∘ e))]
  apply Finset.sum_congr rfl
  intro a _
  have hc : cross d (perm a) = cross d' a ∘ e := by
    funext p i
    simp [cross, perm, hs]
  unfold localWeight
  rw [hc]
  exact congrArg₂ (· * ·)
    (Equiv.prod_comp e (fun p => F (bundle u (cross d' a) p)))
    (Equiv.prod_comp e (fun p => F (bundle v a p)))

abbrev Q (a b : ℕ) := ZMod a × ZMod b

variable (a b : ℕ)

def step (i : Fin 3) : Q a b :=
  if i = 0 then 0 else if i = 1 then (1,0) else (0,1)

def positive : Offsets (Q a b) := fun i => Equiv.addRight (step a b i)

def negative : Offsets (Q a b) := reverse (positive a b)

variable {a b} [NeZero a] [NeZero b]

theorem inversion (F : Ports → ℝ) (u v : Mask (Q a b)) :
    transfer (localWeight F (positive a b)) (fun p => u (-p)) (fun p => v (-p)) =
      transfer (localWeight F (positive a b)) v u := by
  have h (i : Fin 3) (p : Q a b) :
      Equiv.neg _ (positive a b i p) = negative a b i (Equiv.neg _ p) := by
    apply (positive a b i).injective
    unfold negative reverse
    rw [Equiv.apply_symm_apply]
    change -(p + step a b i) + step a b i = -p
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  exact (transfer_congr F _ _ (Equiv.neg _) h u v).trans
    (congrArg (fun M => M u v) (reversed F (positive a b)))

theorem translation (F : Ports → ℝ) (z : Q a b) (u v : Mask (Q a b)) :
    transfer (localWeight F (positive a b)) (fun p => u (p + z)) (fun p => v (p + z)) =
      transfer (localWeight F (positive a b)) u v := by
  exact transfer_congr F _ _ (Equiv.addRight z)
    (fun i p => add_right_comm p (step a b i) z) u v

end
end DiamondDimerizationEntropy.TorusGeometry
