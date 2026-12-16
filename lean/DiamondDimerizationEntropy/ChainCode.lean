module

public import DiamondDimerizationEntropy.Duplicate
public import DiamondDimerizationEntropy.CycleTrace

/-! A coding bound for a cyclic sequence. Conditioning only on the
entrance mask charges at most one extra mask for the whole cycle. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Finset Real
noncomputable section
variable {A X Ω : Type} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Ω]
  {n : ℕ} (u v : A → X)

def path (k : X → A → ℝ) (i : X) (w : Fin n → A) : ℝ :=
  ∏ j, k ((Fin.cons i (fun t => v (w t)) : Fin (n+1) → X) j.castSucc) (w j)

omit [Fintype X] [DecidableEq X] in
theorem path_le (k : X → A → ℝ) (nn : ∀ i a, 0 ≤ k i a)
    (bound : ∀ i, ∑ a, k i a ≤ 1) (n : ℕ) (i : X) :
    ∑ w : Fin n → A, path v k i w ≤ 1 := by
  induction n generalizing i with
  | zero => simp [path]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => A)
    rw [← Equiv.sum_comp e (path v k i),Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun a _ => ?_) (bound i)
    have h (w : Fin n → A) : path v k i (e (a,w)) = k i a * path v k (v a) w := by
      have p (l : Fin (n+1)) : v ((Fin.cons a w : Fin (n+1) → A) l) =
          (Fin.cons (v a) (fun t => v (w t)) : Fin (n+1) → X) l := by
        cases l using Fin.cases <;> simp
      unfold path
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.castSucc_zero,Fin.cons_zero,← Fin.succ_castSucc,
        Fin.cons_succ,p]
    simp_rw [h,← mul_sum]
    exact mul_le_of_le_one_right (nn _ _) (ih _)

structure Code (Ω A X : Type) (u v : A → X) (n : ℕ) where
  slab : Ω → Fin (n+1) → A
  injective : Function.Injective slab
  rotate : ∀ x i, u (slab x (finRotate (n+1) i)) = v (slab x i)

namespace Code
variable {u v} (C : Code Ω A X u v n)

omit [DecidableEq X] in
theorem code_bound (k : X → A → ℝ) (nn : ∀ i a, 0 ≤ k i a)
    (bound : ∀ i, ∑ a, k i a ≤ 1) :
    ∑ x : Ω, ∏ j, k (u (C.slab x j)) (C.slab x j) ≤ Fintype.card X := by
  classical
  let a (x : Ω) := (u (C.slab x 0),C.slab x)
  have hi : Function.Injective a := fun _ _ h => C.injective (congrArg Prod.snd h)
  let f (p : X × (Fin (n+1) → A)) := path v k p.1 p.2
  have e (x : Ω) : f (a x) = ∏ j, k (u (C.slab x j)) (C.slab x j) := by
    unfold f path a
    apply prod_congr rfl
    intro j _
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have h := C.rotate x j.castSucc
      rw [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt] at h
      simp [h]
  simp_rw [← e]
  rw [← sum_image hi.injOn]
  refine le_trans (b := ∑ p, f p)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun p _ _ => prod_nonneg fun _ _ => nn _ _) ?_
  rw [Fintype.sum_prod_type]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun i : X => fun _ => path_le v k nn bound (n+1) i)

variable [Nonempty Ω] [DecidableEq A]

def law : Dist A :=
  (Dist.uniform (Ω × Fin (n+1))).push (fun p => C.slab p.1 p.2)

omit [Fintype X] [DecidableEq X] in
theorem avg_law (f : A → ℝ) :
    C.law.avg f = (∑ x, ∑ j, f (C.slab x j)) / (Fintype.card Ω * ((n:ℝ)+1)) := by
  rw [law,Dist.push_avg,Dist.uniform_avg,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin]
  push_cast
  rfl

omit [Fintype X] [DecidableEq X] in
theorem all_slabs (x : Ω) (j : Fin (n+1)) : 0 < C.law.p (C.slab x j) := by
  refine lt_of_lt_of_le ?_ ((Dist.uniform _).push_ge
    (fun p : Ω × Fin (n+1) => C.slab p.1 p.2) (x,j))
  simp only [Dist.uniform]
  positivity

theorem stationary : C.law.push u = C.law.push v := by
  have e (f : X → ℝ) : (C.law.push u).avg f = (C.law.push v).avg f := by
    rw [Dist.push_avg,Dist.push_avg,avg_law,avg_law]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (finRotate (n+1)) (fun j => f (u (C.slab x j)))]
    simp only [C.rotate]
  ext i
  simpa [Dist.avg] using e (fun x => if x = i then 1 else 0)

variable [Nonempty X]

theorem compress :
    log (Fintype.card Ω) ≤ log (Fintype.card X) +
      ((n:ℝ)+1)*((C.law.push u).info - C.law.info) := by
  let P := C.law
  let z := fun a => P.kernel u (u a) a
  have hp (x : Ω) (i : Fin (n+1)) : 0 < z (C.slab x i) := by
    have h := C.all_slabs x i
    rw [show z _ = P.kernel u (u (C.slab x i)) (C.slab x i) from rfl,
      Dist.kernel,ite_eq_left rfl]
    exact div_pos h (h.trans_le (P.push_ge u _))
  have le := (Dist.uniform Ω).log_sum (fun x => ∏ i, z (C.slab x i))
    (fun x => (prod_pos fun i _ => hp x i).le) (fun x _ => prod_pos fun i _ => hp x i)
    (c := log (Fintype.card X))
    (by rw [exp_log (by positivity)]; exact C.code_bound _ (P.kernel_nn u) (P.kernel_le u))
  have eq : P.avg (fun a => log (z a)) = P.info - (P.push u).info := by
    rw [Dist.info,Dist.info,Dist.push_avg,← Dist.sub]
    apply P.congr
    intro a ha
    unfold z
    rw [Dist.kernel,ite_eq_left rfl,
      log_div ha.ne' (ha.trans_le (P.push_ge u a)).ne']
  have h : (Dist.uniform Ω).avg (fun x => log (∏ i, z (C.slab x i))) =
      ((n:ℝ)+1) * (P.info - (P.push u).info) := by
    rw [← eq,Dist.uniform_avg,show P = C.law from rfl,C.avg_law]
    rw [sum_congr rfl (g := fun x => ∑ i, log (z (C.slab x i)))
      (fun x _ => log_prod (fun i _ => (hp x i).ne'))]
    field_simp
  rw [Dist.sub,h,show (fun a => log ((Dist.uniform Ω).p a)) =
    (fun _ => log (Fintype.card Ω : ℝ)⁻¹) from rfl,Dist.const,log_inv] at le
  change _ ≤ _ + _ * ((P.push u).info - P.info)
  linarith only [le]

end Code
end
end DiamondDimerizationEntropy.FiniteLaw
