module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaCorrelation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaCone

/-! Two incoming stubs have nonpositive covariance even after weighting
other stubs. A wire allows the two off-diagonal states. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset Complex
open scoped ComplexOrder
noncomputable section
variable {Ω ι : Type*} [Fintype Ω] (b : Ω → ι → Bool)

def joint (T : Ω → ℝ) (i j : ι) (a c : Bool) :=
  ∑ x, if b x i = a ∧ b x j = c then T x else 0

variable {b} {T : Ω → ℝ} {s : Finset ι} {i j : ι}

theorem joint_nonneg (h : ∀ x, 0 ≤ T x) (a c : Bool) :
    0 ≤ joint b T i j a c :=
  sum_nonneg fun x _ => by split <;> simp [h]

theorem split_joint (b : Ω → ι → Bool) (T : Ω → ℝ) (i j : ι) (f : Bool → Bool → ℝ) :
    ∑ x, T x * f (b x i) (b x j) =
      joint b T i j false false * f false false + joint b T i j false true * f false true +
      joint b T i j true false * f true false + joint b T i j true true * f true true := by
  unfold joint
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases b x i <;> cases b x j <;> simp

theorem Positive.correlation (h : Positive b T s) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) :
    joint b T i j false false * joint b T i j true true ≤
    joint b T i j false true * joint b T i j true false := by
  classical
  have p := h.restrict (show ({i,j} : Finset ι) ⊆ s from
    insert_subset hi (singleton_subset_iff.mpr hj)) (fun _ => 3)
  let z := joint b T i j
  have e : moment b T {i,j} (fun _ => 3) =
      (((z false true * z true false - z false false * z true true) +
        (z true false * z false true - z true true * z false false) : ℝ) : ℂ) := by
    unfold moment z joint
    simp only [prod_insert (show i ∉ ({j} : Finset ι) by simp [ne]),prod_singleton,
      sum_mul,mul_sum, ← sum_sub_distrib,← sum_add_distrib,ofReal_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    cases b x i <;> cases b x j <;> cases b y i <;> cases b y j <;>
      norm_num [difference,I_mul_I,mul_comm]
  rw [e,zero_le_real] at p
  change z false false * z true true ≤ z false true * z true false
  linarith

theorem wire_mass (b : Ω → ι → Bool) (T : Ω → ℝ) (i j : ι) :
    ∑ x, T x * cross (b x i) (b x j) =
    joint b T i j false true + joint b T i j true false := by
  rw [split_joint]
  simp [cross]

end
end DiamondDimerizationEntropy.Replica
