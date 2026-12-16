module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Elementary finite probability laws used for reflection. The ratios
below need no positivity hypothesis outside the support. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Real Finset
noncomputable section
variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]

@[ext] structure Dist (A : Type) [Fintype A] where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Dist
variable (P : Dist A)

def avg (f : A → ℝ) := ∑ a, P.p a * f a

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : P.avg f ≤ P.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nn a)

theorem congr {f g : A → ℝ} (h : ∀ a, 0 < P.p a → f a = g a) : P.avg f = P.avg g := by
  refine sum_congr rfl fun a _ => ?_
  rcases (P.nn a).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  rw [h a hp]

@[simp] theorem const (r : ℝ) : P.avg (fun _ => r) = r := by
  rw [avg,← sum_mul,P.total,one_mul]

theorem add (f g : A → ℝ) : P.avg (fun a => f a + g a) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem sub (f g : A → ℝ) : P.avg (fun a => f a - g a) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem mul (r : ℝ) (f : A → ℝ) : P.avg (fun a => r * f a) = r * P.avg f := by
  simp only [avg,mul_left_comm r,mul_sum]

theorem sum {ι : Type} (I : Finset ι) (f : ι → A → ℝ) :
    P.avg (fun a => ∑ i ∈ I, f i a) = ∑ i ∈ I, P.avg (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem square (f : A → ℝ) : (P.avg f)^2 ≤ P.avg (fun a => (f a)^2) := by
  have e := P.mono (f := fun a => 2 * P.avg f * f a - (P.avg f)^2)
    (g := fun a => (f a)^2) (fun a => by nlinarith [sq_nonneg (f a - P.avg f)])
  rw [P.sub,P.mul,P.const] at e
  linarith

def uniform (A : Type) [Fintype A] [Nonempty A] : Dist A where
  p _ := (Fintype.card A : ℝ)⁻¹
  nn _ := by positivity
  total := by simp [nsmul_eq_mul]

theorem uniform_avg [Nonempty A] (f : A → ℝ) :
    (uniform A).avg f = (∑ x, f x) / Fintype.card A := by
  simp only [avg,uniform,← mul_sum,div_eq_inv_mul]

variable [DecidableEq X] (u : A → X)

def push : Dist X where
  p i := ∑ a, if u a = i then P.p a else 0
  nn _ := sum_nonneg fun a _ => by split; exact P.nn _; exact le_rfl
  total := by rw [sum_comm]; simp [P.total]

theorem push_avg (g : X → ℝ) : (P.push u).avg g = P.avg (fun a => g (u a)) := by
  simp only [avg,push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem push_ge (a : A) : P.p a ≤ (P.push u).p (u a) := by
  change _ ≤ ∑ b, if u b = u a then P.p b else 0
  refine le_trans ?_ (single_le_sum (f := fun b => if u b = u a then P.p b else 0)
    (fun b _ => ?_) (mem_univ a))
  · simp
  split; exact P.nn _; exact le_rfl

def kernel (i : X) (a : A) := if u a = i then P.p a / (P.push u).p i else 0

theorem kernel_nn (i : X) (a : A) : 0 ≤ P.kernel u i a := by
  unfold kernel
  split; exact div_nonneg (P.nn _) ((P.push u).nn _); exact le_rfl

theorem kernel_sum (i : X) :
    ∑ a, P.kernel u i a = (P.push u).p i / (P.push u).p i := by
  change _ = (∑ a, if u a = i then P.p a else 0) / (P.push u).p i
  simp only [sum_div,kernel,ite_div,zero_div]

theorem kernel_le (i : X) : ∑ a, P.kernel u i a ≤ 1 := by
  rw [P.kernel_sum]
  by_cases h : (P.push u).p i = 0
  · simp [h]
  rw [div_self h]

theorem disintegrate (a : A) :
    (P.push u).p (u a) * P.kernel u (u a) a = P.p a := by
  rw [kernel,ite_eq_left rfl]
  rcases (P.nn a).eq_or_lt with h|h
  · simp [← h]
  exact mul_div_cancel₀ _ (h.trans_le (P.push_ge u a)).ne'

theorem kernel_avg (f : A → ℝ) :
    (P.push u).avg (fun i => ∑ a, P.kernel u i a * f a) = P.avg f := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (u a)]
  · rw [← mul_assoc,disintegrate]
  · intro i _ ne; simp [kernel,Ne.symm ne]
  · simp

/-- Finite log-sum inequality, including zero weights off the support. -/
theorem log_sum (f : A → ℝ) (nn : ∀ a, 0 ≤ f a)
    (pos : ∀ a, 0 < P.p a → 0 < f a) {c : ℝ}
    (mass : ∑ a, f a ≤ exp c) :
    P.avg (fun a => log (f a) - log (P.p a)) ≤ c := by
  have e : P.avg (fun a => log (f a) - log (P.p a) - c + 1) ≤
      (∑ a, f a) / exp c := by
    rw [avg,sum_div]
    refine sum_le_sum fun a _ => ?_
    rcases (P.nn a).eq_or_lt with z|p
    · rw [← z,zero_mul]; exact div_nonneg (nn _) (exp_pos _).le
    have l := mul_le_mul_of_nonneg_left
      (add_one_le_exp (log (f a) - log (P.p a) - c)) p.le
    rw [exp_sub,exp_sub,exp_log (pos a p),exp_log p,← mul_div_assoc,
      mul_div_cancel₀ _ p.ne'] at l
    exact l
  rw [P.add,P.sub _ (fun _ => c),P.const,P.const] at e
  linarith only [e,(div_le_one (exp_pos c)).mpr mass]
end Dist
end
end DiamondDimerizationEntropy.FiniteLaw
