module

public import DiamondDimerizationEntropy.DiscreteLaw

/-! Two conditionally independent copies of a finite slab. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw.Dist
open Finset Real
noncomputable section
variable {A X : Type} [Fintype A] [Fintype X] [DecidableEq X] (P : Dist A) (u : A → X)

theorem branch (a : A) :
    ∑ b, P.p a * P.kernel u (u a) b = P.p a := by
  rw [← mul_sum,P.kernel_sum]
  rcases (P.nn a).eq_or_lt with h|h
  · rw [← h,zero_mul]
  rw [div_self (h.trans_le (P.push_ge u a)).ne',mul_one]

def dup : Dist (A × A) where
  p z := P.p z.1 * P.kernel u (u z.1) z.2
  nn z := mul_nonneg (P.nn _) (P.kernel_nn _ _ _)
  total := by rw [Fintype.sum_prod_type]; simp only [P.branch,P.total]

theorem dup_eq (a b : A) : (P.dup u).p (a,b) = (P.dup u).p (b,a) := by
  change P.p a * P.kernel u (u a) b = P.p b * P.kernel u (u b) a
  by_cases h : u a = u b
  · simp only [kernel,h,ite_true]; ring
  simp [kernel,h,Ne.symm h]

theorem dup_pos {z : A × A} (h : 0 < (P.dup u).p z) :
    0 < P.p z.1 ∧ 0 < P.p z.2 ∧ u z.1 = u z.2 := by
  rcases z with ⟨a,b⟩
  change 0 < P.p a * P.kernel u (u a) b at h
  have ha := pos_of_mul_pos_left h (P.kernel_nn u _ _)
  have k := pos_of_mul_pos_right h (P.nn a)
  unfold kernel at k
  split at k
  next e =>
    rcases (P.nn b).eq_or_lt with f|f
    · rw [← f,zero_div] at k
      exact (lt_irrefl _ k).elim
    exact ⟨ha,f,e.symm⟩
  exact (lt_irrefl _ k).elim

theorem dup_fst (f : A → ℝ) : (P.dup u).avg (fun z => f z.1) = P.avg f := by
  rw [avg,avg,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [dup,← sum_mul,branch]

theorem dup_snd (f : A → ℝ) : (P.dup u).avg (fun z => f z.2) = P.avg f := by
  rw [← P.dup_fst u f,avg,avg,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [dup_eq P u b a]

theorem both (f : A → ℝ) : (P.avg f)^2 ≤ (P.dup u).avg (fun z => f z.1 * f z.2) := by
  let k := fun i => ∑ a, P.kernel u i a * f a
  have h (i : X) (a : A) : P.kernel u i a * k i = P.kernel u i a * k (u a) := by
    by_cases e : u a = i
    · rw [e]
    simp [kernel,e]
  have e : (P.push u).avg (fun i => (k i)^2) =
      P.avg (fun a => f a * k (u a)) := by
    rw [← P.kernel_avg u (fun a => f a * k (u a))]
    apply congrArg (P.push u).avg
    funext i
    rw [sq,show k i * k i = (∑ a, P.kernel u i a * f a) * k i from rfl,sum_mul]
    exact sum_congr rfl fun a _ => by rw [mul_right_comm,h,mul_assoc,mul_comm (k (u a))]
  refine le_trans (b := (P.push u).avg (fun i => (k i)^2)) ?_ ?_
  · rw [← P.kernel_avg u f]
    exact (P.push u).square k
  rw [e,avg,avg,Fintype.sum_prod_type]
  exact le_of_eq (sum_congr rfl fun a _ => by
    simp only [dup,k,mul_sum]
    exact sum_congr rfl fun b _ => by ring)

def info := P.avg (fun a => log (P.p a))

theorem dup_info : (P.dup u).info = 2 * P.info - (P.push u).info := by
  have e := (P.dup u).congr (f := fun z => log ((P.dup u).p z))
    (g := fun z => log (P.p z.1) + log (P.p z.2) - log ((P.push u).p (u z.1))) (by
      intro z hz
      obtain ⟨a,b,d⟩ := P.dup_pos u hz
      have c := a.trans_le (P.push_ge u _)
      simp only [dup,kernel,d.symm,ite_true,log_mul a.ne' (div_pos b c).ne',
        log_div b.ne' c.ne']
      ring)
  unfold info
  rw [e,sub,add,dup_fst P u (fun a => log (P.p a)),dup_snd P u (fun a => log (P.p a)),
    dup_fst P u (fun a => log ((P.push u).p (u a))),
    push_avg,two_mul]

end
end DiamondDimerizationEntropy.FiniteLaw.Dist
