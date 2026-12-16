module

public import DiamondDimerizationEntropy.ChainCode
public import DiamondDimerizationEntropy.TraceNorm

/-! The entrance mask is shared by two outward-facing slabs. The two
exit masks carry square roots of the same probability law. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {A X : Type} [Fintype A] [Fintype X] [DecidableEq X]
  (u v : A → X)

def counts : Matrix X X ℝ :=
  Matrix.of fun i j => ∑ a, if u a = i ∧ v a = j then (1:ℝ) else 0

def paired (f : X → ℝ) (z : A × A) :=
  if u z.1 = u z.2 then f (v z.1) * f (v z.2) else 0

theorem act (f : X → ℝ) (i : X) :
    (counts u v *ᵥ f) i = ∑ a, if u a = i then f (v a) else 0 := by
  simp only [counts,mulVec,dotProduct,of_apply,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : u a = i <;> simp [h]

theorem paired_sum (f : X → ℝ) :
    ∑ z, paired u v f z = ∑ i, ((counts u v *ᵥ f) i)^2 := by
  simp only [act,sq,sum_mul,mul_sum]
  rw [Fintype.sum_prod_type,sum_comm (s := (univ : Finset X))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [paired,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  split_ifs <;> simp_all [eq_comm,mul_comm]

def root (μ : Dist X) (x : X) := Real.sqrt (μ.p x)

theorem paired_bound (μ : Dist X) :
    ∑ z, paired u v (root μ) z ≤ ‖counts u v‖^2 := by
  let f : EuclideanSpace ℝ X := (EuclideanSpace.equiv X ℝ).symm (root μ)
  have norm : ‖f‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i, (√(μ.p i))^2 = 1
    simp only [Real.sq_sqrt (μ.nn _),μ.total]
  have le := pow_le_pow_left₀ (norm_nonneg _) ((counts u v).l2_opNorm_mulVec f) 2
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,norm,mul_one] at le
  rw [paired_sum]
  exact le

namespace Dist
variable (P : Dist A)

theorem push_pos {a : A} (ha : 0 < P.p a) : 0 < (P.push u).p (u a) :=
  ha.trans_le (P.push_ge u a)

theorem pair_pos (stat : P.push u = P.push v) {z : A × A}
    (hz : 0 < (P.dup u).p z) : 0 < paired u v (root (P.push u)) z := by
  obtain ⟨a,b,d⟩ := P.dup_pos u hz
  rw [paired,ite_eq_left d,stat]
  exact mul_pos (sqrt_pos.mpr (P.push_pos v a)) (sqrt_pos.mpr (P.push_pos v b))

theorem log_pair (stat : P.push u = P.push v) :
    (P.dup u).avg (fun z => log (paired u v (root (P.push u)) z)) = (P.push u).info := by
  let f := fun a => log ((P.push v).p (v a))
  have h (z : A × A) (hz : 0 < (P.dup u).p z) :
      log (paired u v (root (P.push u)) z) = (1/2)*f z.1 + (1/2)*f z.2 := by
    obtain ⟨a,b,d⟩ := P.dup_pos u hz
    have x := P.push_pos v a
    have y := P.push_pos v b
    rw [paired,ite_eq_left d,stat,root,root,
      log_mul (sqrt_pos.mpr x).ne' (sqrt_pos.mpr y).ne',log_sqrt x.le,log_sqrt y.le]
    unfold f; ring
  rw [(P.dup u).congr h,add,mul,mul,P.dup_fst u f,P.dup_snd u f,stat,info,push_avg]
  unfold f; ring

theorem test (stat : P.push u = P.push v) (F : A × A → ℝ) (hp : ∀ z, 0 < F z)
    {c : ℝ} (bound : ∑ z, paired u v (root (P.push u)) z * F z ≤ exp c) :
    (P.dup u).avg (fun z => log (F z)) + 2 * ((P.push u).info - P.info) ≤ c := by
  let w := paired u v (root (P.push u))
  have h := (P.dup u).log_sum (fun z => w z * F z)
    (fun z => mul_nonneg (by unfold w paired root; split <;> positivity) (hp z).le)
    (fun z hz => mul_pos (P.pair_pos u v stat hz) (hp z)) bound
  have e (z : A × A) (hz : 0 < (P.dup u).p z) :
      log (w z * F z) = log (w z) + log (F z) :=
    log_mul (P.pair_pos u v stat hz).ne' (hp _).ne'
  rw [sub,(P.dup u).congr e,add] at h
  change (P.dup u).avg (fun z => log (paired u v (root (P.push u)) z)) +
    (P.dup u).avg (fun z => log (F z)) - (P.dup u).info ≤ c at h
  rw [P.log_pair u v stat,dup_info] at h
  linarith

end Dist
end
end DiamondDimerizationEntropy.FiniteLaw
