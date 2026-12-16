module

public import DiamondDimerizationEntropy.SlabGain

/-! A single test of the two local readings. Any outer event can be
chosen. Its probability need not be estimated until after resampling. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Finset Real
noncomputable section
variable {L Y E : Type} [Fintype L] [Fintype Y] [DecidableEq E] [DecidableEq Y]

structure Window (L Y E : Type) where
  mask : L → Y
  wall : L → E

namespace Window
variable (W : Window L Y E) (e : E) (f : Y → ℝ)

def event := univ.filter fun l => W.wall l = e
def joint := (W.event e ×ˢ W.event e).filter fun p => W.mask p.1 = W.mask p.2
def mass := ∑ l ∈ W.event e, f (W.mask l)
def full := ∑ l, f (W.mask l)

def price (L Y : Type) [Fintype L] [Fintype Y] : ℝ := (Fintype.card L : ℝ)^2 * Fintype.card Y

def flag (l : L) : ℝ := if W.wall l = e then 1 else 0

def score (p : L × L) : ℝ :=
  (W.mass e f)^2 * (W.flag e p.1 * W.flag e p.2) - price L Y * f (W.mask p.1)^2

theorem cauchy : (W.mass e f)^2 ≤ (Fintype.card Y : ℝ) *
    ∑ p ∈ W.joint e, f (W.mask p.1)^2 := by
  let z := fun y => ∑ l ∈ W.event e, if W.mask l = y then f (W.mask l) else 0
  have h : ∑ y, z y = W.mass e f := by
    unfold z
    rw [sum_comm]
    simp [mass]
  have eq : ∑ y, (z y)^2 = ∑ p ∈ W.joint e, f (W.mask p.1)^2 := by
    rw [joint,sum_filter,sum_product]
    unfold z
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    by_cases h : W.mask a = W.mask b
    · simp [h]
    · simp [h]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset Y) (fun _ => (1:ℝ)) z
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,h,eq] using cs

theorem joint_bound : (∑ p ∈ W.joint e, W.score e f p) ≤ 0 := by
  have a (p : L × L) (hp : p ∈ W.joint e) :
      W.score e f p = (W.mass e f)^2 - price L Y * f (W.mask p.1)^2 := by
    obtain ⟨h,k⟩ := mem_product.mp (mem_filter.mp hp).1
    simp [score,flag,(mem_filter.mp h).2,(mem_filter.mp k).2]
  rw [sum_congr rfl a,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sub_nonpos]
  have k : ((W.joint e).card : ℝ) ≤ (Fintype.card L : ℝ)^2 := by
    have h := card_le_univ (W.joint e)
    rw [Fintype.card_prod,← sq] at h
    exact_mod_cast h
  rw [price,mul_assoc]
  exact mul_le_mul k (W.cauchy e f) (sq_nonneg _) (sq_nonneg _)

/-- If the two masks agree, the score is nonpositive outside the joint event. -/
theorem off_joint {p : L × L} (eq : W.mask p.1 = W.mask p.2) (off : p ∉ W.joint e) :
    W.score e f p ≤ 0 := by
  simp only [joint,event,mem_filter,mem_product,mem_univ,true_and,eq,and_true] at off
  have z : W.flag e p.1 * W.flag e p.2 = 0 := by
    unfold flag
    split_ifs <;> simp_all
  rw [score,z,mul_zero,zero_sub]
  unfold price; exact neg_nonpos.mpr (by positivity)

omit [DecidableEq Y] in
theorem expected {A X : Type} [Fintype A] [Fintype X] [DecidableEq X]
    (P : Dist A) (u : A → X) (r : A → L) :
    (W.mass e f)^2 * (P.avg (fun a => W.flag e (r a)))^2 -
        price L Y * P.avg (fun a => f (W.mask (r a))^2) ≤
      (P.dup u).avg (fun z => W.score e f (r z.1,r z.2)) := by
  simp only [score]
  rw [Dist.sub,Dist.mul,Dist.mul,Dist.dup_fst P u (fun a => f (W.mask (r a))^2)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (P.both u (fun a => W.flag e (r a)))
    (sq_nonneg _)) le_rfl

end Window
end
end DiamondDimerizationEntropy.FiniteLaw
