module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismDrift.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismPeriods

/-! Averages over complete horizontal periods become periodic in
the limit. We leave a growing margin at both ends, so Kirchhoff's
equations pass to the limit pointwise on the whole raw lattice. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {P : ℕ}

theorem telescope (a : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Ico a (a+n), (f (i+1)-f i)) = f (a+n)-f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Ico a (a+↑(n+1)) = insert (a+n) (Ico a (a+n)) := by
      ext i; simp; omega
    rw [e,sum_insert (by simp),ih,Nat.cast_succ,← add_assoc]
    ring

theorem Cycle.of_axes {E : Type*} {f : Raw → E}
    (h : ∀ v, v = (1,0) ∨ v = (0,1) → ∀ p, f (move P v p) = f p) : Cycle P f := by
  have iter (v : Raw) (hv : v = (1,0) ∨ v = (0,1)) (j : ℤ) (p : Raw) :
      f (move P (j • v) p) = f p := by
    induction j using Int.induction_on with
    | zero => simp [move]
    | succ i ih =>
      rw [add_smul,one_smul,add_comm _ v,← move_comp,h v hv,ih]
    | pred i ih =>
      rw [← h v hv,move_comp,sub_smul,one_smul,add_sub_cancel,ih]
  rintro ⟨a,b⟩ p
  rw [show (a,b) = a • ((1,0) : Raw) + b • ((0,1) : Raw) by ext <;> simp,
    ← move_comp,iter _ (.inl rfl),iter _ (.inr rfl)]


end
end DiamondDimerizationEntropy.Prism
