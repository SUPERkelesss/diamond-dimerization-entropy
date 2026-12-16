module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenSubmod.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaSubmod
public import DiamondDimerizationEntropy.OpenAction

/-! The same finite prism works for the four potentials in the
submodular inequality. Only incoming stubs occur on this face. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Finset Replica ColorVertex Real ClosedIce
noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N] {r : Routing N}
  {w : Finset (Slot N)} {t : Finset (Port N)}

theorem submod (a : Exposed r w t) (side : ∀ k ∈ t, k.1.2 = true) (f g : Port N → ℝ) :
    action r w t (f ⊓ g) + action r w t (f ⊔ g) ≤ action r w t f + action r w t g := by
  let b := fun x : Filling r w => incoming x.val
  have h (v : Port N → ℝ) : log (raw r w t v) = priceAt b t v := by
    unfold priceAt massAt raw count
    congr 1
    refine sum_congr rfl fun z _ => congrArg exp (sum_congr rfl fun k hk => ?_)
    simp only [b,incoming,side k hk,ite_true]
  have e : (∑ k ∈ t, (f ⊓ g) k * (1/4)) + (∑ k ∈ t, (f ⊔ g) k * (1/4)) =
      (∑ k ∈ t, f k * (1/4)) + (∑ k ∈ t, g k * (1/4)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [← add_mul,← add_mul,Pi.inf_apply,Pi.sup_apply,min_add_max]
  simp only [action,h]
  linarith only [e,(positive r w a).submod f g]

end
end DiamondDimerizationEntropy.OpenRouting
