module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DartReturn.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.Trail

variable {α : Type}

def Hit (T : Equiv.Perm α) (A : α → Prop) (x : α) (t : ℕ) :=
  (∀ j < t, A ((T^j) x)) ∧ ¬A ((T^t) x)

theorem Hit.unique {T : Equiv.Perm α} {A : α → Prop} {x : α} {m n : ℕ}
    (h : Hit T A x m) (g : Hit T A x n) : m = n :=
  le_antisymm (le_of_not_gt (fun lt => g.2 (h.1 n lt)))
    (le_of_not_gt (fun lt => h.2 (g.1 m lt)))

theorem Hit.back (T : Equiv.Perm α) (A : α → Prop) (r : α → α)
    (rt : ∀ x, T (r (T x)) = r x) (edge : ∀ x, A (r (T x)) ↔ A x)
    {x : α} {t : ℕ} (h : Hit T A x t) (base : ¬A (r x)) :
    Hit T A (r ((T^t) x)) t := by
  have rev (j : ℕ) (hj : j ≤ t) :
      (T^j) (r ((T^t) x)) = r ((T^(t-j)) x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih (by omega),
        show t-j = t-(j+1)+1 by omega,pow_succ',Equiv.Perm.mul_apply,rt]
  constructor
  · intro j hj
    rw [rev j hj.le,show t-j = t-j-1+1 by omega,pow_succ',Equiv.Perm.mul_apply,edge]
    exact h.1 _ (by omega)
  · rw [rev t le_rfl,Nat.sub_self,pow_zero]
    exact base

theorem Hit.same (T U : Equiv.Perm α) (A : α → Prop)
    (same : ∀ x, A x → T x = U x) {x : α} {t : ℕ} (h : Hit T A x t) :
    (T^t) x = (U^t) x := by
  suffices aux : ∀ j ≤ t, (T^j) x = (U^j) x from aux t le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      same _ (h.1 j hj),ih (by omega)]

end DiamondDimerizationEntropy.Trail
