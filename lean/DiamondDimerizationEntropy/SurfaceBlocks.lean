module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SurfaceBlocks.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsEnvelope
public import DiamondDimerizationEntropy.DimerCenter
public import DiamondDimerizationEntropy.ReplicaMatching
import Mathlib.Algebra.BigOperators.Field

/-! Collections of free diamond cubes and an arbitrary finite exterior.
All exponentials here are partition sums, before normalization. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SurfaceBlocks
open Grid3 GridIce PairGraph Finset Real
noncomputable section

abbrev Block (d : ℕ) := Table diamond (cube 0 d)
abbrev Field (d : ℕ) := LocalField diamond (cube 0 d)
abbrev Cost (d : ℕ) := Price diamond (cube 0 d)
abbrev Fields (d : ℕ) (I : Type) := I → Field d
abbrev Score (d : ℕ) (I : Type) := Fields d I →ₗ[ℝ] ℝ

def half (d : ℕ) (I : Type) : Fields d I := fun _ _ => 1/4

variable {I E : Type} {d : ℕ}

/-- Coordinates on each cube include the incoming stubs. -/
def values (x : I → Block d) : Fields d I := fun i => marks (x i).val

def Feasible (F : Fields d I) := ∀ i, FeasibleBlock (F i)

def Rate (F : Fields d I) (H : I → ℝ) :=
  ∀ i, ∀ L : Cost d, H i + L (F i) ≤ logBlock L

theorem half_feasible : Feasible (half d I) :=
  fun _ => feasible_flat (a := fun _ => 1/4)
    ⟨fun _ => by norm_num,by norm_num⟩

theorem half_rate : Rate (half d I) (fun _ => vol d * bulkP 0) := by
  have f : (fun _ : Fin 4 => (1:ℝ)/4) ∈ domain :=
    ⟨fun _ => by norm_num,by norm_num⟩
  intro i L
  rw [← entropy_center]
  exact flat_lower f L

variable [Fintype I]

def separate (L : I → Cost d) : Score d I where
  toFun F := ∑ i, L i (F i)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

theorem separate_apply (L : I → Cost d) (F : Fields d I) :
    separate L F = ∑ i, L i (F i) := rfl

theorem split (A : Score d I) : ∃ L, A = separate L := by
  classical
  let L := fun i => A.comp (LinearMap.single ℝ (fun _ : I => Field d) i)
  refine ⟨L,LinearMap.ext fun F => ?_⟩
  rw [separate_apply]
  simp only [L,LinearMap.comp_apply,← map_sum]
  refine congrArg A ?_
  funext i
  simp [Pi.single_apply]

variable [DecidableEq I]

theorem product (L : I → Cost d) :
    ∑ x : I → Block d, exp (separate L (values x)) = exp (∑ i, logBlock (L i)) := by
  rw [exp_sum]
  have h (i : I) : exp (logBlock (L i)) =
      ∑ X : Block d, exp (L i (marks X.val)) :=
    exp_log (sum_pos (fun _ _ => exp_pos _) univ_nonempty)
  simp_rw [h]
  rw [Fintype.prod_sum (fun (i : I) (X : Block d) => exp (L i (marks X.val)))]
  exact sum_congr rfl fun x _ => exp_sum _ _

theorem Rate.product_lower {H : I → ℝ} {F : Fields d I} (h : Rate F H) (A : Score d I) :
    exp ((∑ i, H i) + A F) ≤ ∑ x : I → Block d, exp (A (values x)) := by
  obtain ⟨L,rfl⟩ := split A
  rw [product,exp_le_exp,separate_apply,← sum_add_distrib]
  exact sum_le_sum fun i _ => h i _

variable [Fintype E]
abbrev Sample (d : ℕ) (I E : Type) := E × (I → Block d)

def uncut (A : Score d I) (q : E → ℝ) :=
  ∑ x : Sample d I E, exp (A (values x.2) + q x.1)

theorem Rate.lower {H : I → ℝ} {F : Fields d I} (h : Rate F H) (A : Score d I)
    (q : E → ℝ) (bal : ∑ e, q e = 0) :
    Fintype.card E * exp ((∑ i, H i) + A F) ≤ uncut A q := by
  have le : (Fintype.card E : ℝ) ≤ ∑ e, exp (q e) := by
    have z := sum_le_sum (s := univ) (fun e _ => add_one_le_exp (q e))
    simpa [sum_add_distrib,bal] using z
  rw [uncut,Fintype.sum_prod_type]
  simp only [exp_add,← sum_mul,← mul_sum]
  rw [mul_comm (Fintype.card E : ℝ),← exp_add]
  exact mul_le_mul (h.product_lower A) le (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => (exp_pos _).le)

end
end DiamondDimerizationEntropy.SurfaceBlocks
