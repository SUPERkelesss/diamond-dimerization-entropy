module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SurfaceEnsemble.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SurfaceBlocks
import Mathlib.Algebra.BigOperators.Field

/-! A tilted ensemble on a subset of the product state space.
The entire constraint enters through one weight between zero and one. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SurfaceBlocks
open Grid3 GridIce PairGraph Finset Real
noncomputable section

variable {Ω I : Type} [Fintype Ω] {d : ℕ}

theorem averaged_feasible (x : Ω → I → Block d) {p : Ω → ℝ}
    (hp : ∀ o, 0 ≤ p o) (total : ∑ o, p o = 1) :
    Feasible (∑ o, p o • values (x o)) := by
  have each (o : Ω) (i : I) : FeasibleBlock (values (x o) i) := by
    apply feasible_iff.mpr
    refine ⟨fun e _ => ?_,(legal_iff _ _ _).mp (x o i).property.1⟩
    unfold flow
    cases (x o i).val e <;> simp
  intro i
  let A := FlowHall.divergence (tail diamond (cube 0 d)) (head diamond (cube 0 d))
  have core (o : Ω) : A (values (x o) i) = budget (cube 0 d) 1 := (each o i).2.2
  have eq : (∑ o, p o • values (x o)) i = ∑ o, p o • values (x o) i := by simp
  rw [eq]
  refine ⟨fun e => ?_,fun e => ?_,?_⟩
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact sum_nonneg (fun o _ => mul_nonneg (hp o) ((each o i).1 e))
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
    exact (sum_le_sum fun o _ =>
      mul_le_of_le_one_right (hp o) ((each o i).2.1 e)).trans_eq total
  · change A _ = _
    simp only [map_sum,map_smul,core,← sum_smul,total,one_smul]

theorem ensemble {V : Type} [AddCommGroup V] [Module ℝ V]
    (x : Ω → V) (A : V →ₗ[ℝ] ℝ) (w : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o ∧ w o ≤ 1) {Z : ℝ}
    (eq : Z = ∑ o, exp (A (x o)) * w o) (pos : 0 < Z) :
    ∃ p : Ω → ℝ, (∀ o, 0 ≤ p o) ∧ (∑ o, p o = 1) ∧
      (∀ o, w o = 0 → p o = 0) ∧
      ∀ L : V →ₗ[ℝ] ℝ, ∀ c, (∑ o, exp (L (x o))) ≤ exp c →
        log Z + L (∑ o, p o • x o) ≤ c + A (∑ o, p o • x o) := by
  let p := fun o => exp (A (x o)) * w o / Z
  have hp (o) : 0 ≤ p o := div_nonneg (mul_nonneg (exp_pos _).le (hw o).1) pos.le
  have tot : ∑ o, p o = 1 := by
    simp only [p,← sum_div,← eq,div_self pos.ne']
  refine ⟨p,hp,tot,fun o h => by simp [p,h],?_⟩
  intro L c le
  have q : (∑ o, p o * exp (L (x o) - A (x o))) ≤ exp (c - log Z) := by
    simp only [p, div_mul_eq_mul_div, ← sum_div, exp_sub,exp_log pos]
    refine div_le_div_of_nonneg_right ((sum_le_sum fun o _ => ?_).trans le) pos.le
    rw [mul_right_comm, mul_div_cancel₀ _ (exp_pos _).ne']
    exact mul_le_of_le_one_right (exp_pos _).le (hw o).2
  have hb := LocalEdit.jensen p (fun o => L (x o) - A (x o)) hp tot q
  simp only [map_sum,map_smul,smul_eq_mul,mul_sub,sum_sub_distrib] at hb ⊢
  linarith only [hb]

end
end DiamondDimerizationEntropy.SurfaceBlocks
