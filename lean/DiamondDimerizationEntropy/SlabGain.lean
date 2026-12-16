module

public import DiamondDimerizationEntropy.SlabNorm
public import DiamondDimerizationEntropy.JensenInsertion

/-!
A family of disjoint tests costs at most the gap between a cyclic
partition sum and the Euclidean norm bound. This avoids use of
relative entropy on infinite conditional laws.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {A X Ω I : Type} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Ω]
  {n : ℕ} {u v : A → X} {B t ε : ℝ}

theorem small {ε B : ℝ} (he : 0 < ε) (hb : 0 ≤ B) :
    ∃ t : ℝ, 0 < t ∧ t * B ≤ 1/2 ∧ 0 < t*ε - (t*B)^2 := by
  let t := min ((1/2)/(B+1)) (ε/(B^2+1))
  have p : 0 < t := by unfold t; positivity
  have a : t*(B+1) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have b : t*(B^2+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t,p,by linarith,sub_pos.mpr ?_⟩
  rw [mul_pow,sq t,mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith) p

theorem factor_bound {x : ℝ} (ht : 0 < t) (hs : t*B ≤ 1/2) (hx : |x| ≤ B) :
    |t*x| ≤ 1/2 ∧ 0 < 1+t*x := by
  have m : |t*x| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos ht]; exact (mul_le_mul_of_nonneg_left hx ht.le).trans hs
  exact ⟨m,by linarith [(abs_le.mp m).1]⟩

theorem log_gain (P : Dist A) (g : I → A → ℝ) (s : Finset I)
    (ht : 0 < t) (hs : t*B ≤ 1/2)
    (bound : ∀ i a, |g i a| ≤ B) (lower : ∀ i, ε ≤ P.avg (g i)) :
    s.card * (t*ε - (t*B)^2) ≤ P.avg (fun a => log (∏ i ∈ s, (1+t*g i a))) := by
  have step (i : I) : t*ε - (t*B)^2 ≤ P.avg (fun a => log (1+t*g i a)) := by
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (lower i) ht.le) le_rfl) ?_
    rw [← P.mul,← P.const ((t*B)^2),← P.sub]
    refine P.mono fun a => le_trans ?_
      (JensenInsertion.log_one_add_lower _ (factor_bound ht hs (bound i a)).1)
    rw [mul_pow,mul_pow]
    have r := pow_le_pow_left₀ (abs_nonneg _) (bound i a) 2
    rw [sq_abs] at r
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left r (sq_nonneg _)) _
  have e (a : A) : log (∏ i ∈ s, (1+t*g i a)) = ∑ i ∈ s, log (1+t*g i a) :=
    log_prod fun i _ => (factor_bound ht hs (bound i a)).2.ne'
  simp_rw [e]
  rw [P.sum s (fun i a => log (1+t*g i a))]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) (fun i _ => step i)

variable [Nonempty Ω] [DecidableEq A] [Nonempty X]

theorem Code.gain (C : Code Ω A X u v n) (s : Finset I) (g : I → A × A → ℝ)
    (ht : 0 < t) (hs : t*B ≤ 1/2)
    (bound : ∀ i z, |g i z| ≤ B)
    (lower : ∀ i, ε ≤ (C.law.dup u).avg (g i))
    (test : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
      (∑ z, paired u v f z * ∏ i ∈ s, (1+t*g i z)) ≤ ∑ z, paired u v f z)
    {c : ℝ} (norm : ‖counts u v‖ ≤ exp c) :
    2 * log (Fintype.card Ω) + ((n:ℝ)+1) * s.card * (t*ε - (t*B)^2) ≤
      2 * log (Fintype.card X) + 2*((n:ℝ)+1)*c := by
  let F := fun z => ∏ i ∈ s, (1+t*g i z)
  have pos (z : A × A) : 0 < F z :=
    prod_pos fun i _ => (factor_bound ht hs (bound i z)).2
  have mass : (∑ z, paired u v (root (C.law.push u)) z * F z) ≤ exp (2*c) := by
    refine le_trans (test _ (fun _ => sqrt_nonneg _)) ?_
    refine le_trans (paired_bound u v _) ?_
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) norm 2
  have le := C.law.test u v C.stationary F pos mass
  have ge : s.card * (t*ε - (t*B)^2) ≤ (C.law.dup u).avg (fun z => log (F z)) :=
    log_gain _ g s ht hs bound lower
  have one : 0 ≤ (n:ℝ)+1 := by positivity
  linarith only [mul_le_mul_of_nonneg_left le one,mul_le_mul_of_nonneg_left ge one,C.compress]

end
end DiamondDimerizationEntropy.FiniteLaw
