module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaSupport.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaMatching

/-! The transform on a support, its reindexing, and tests depending
on a product of arbitrary nonnegative stub activities. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset Real Complex
open scoped ComplexOrder
noncomputable section
variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ] {s : Finset ι}
  {b : Ω → ι → Bool} {T : Ω → ℝ}

theorem Positive.pull (p : Positive b T s) (e : Γ ≃ Ω) :
    Positive (fun x => b (e x)) (fun x => T (e x)) s := by
  intro l
  have h := p l
  unfold moment at h ⊢
  rw [← Equiv.sum_comp e] at h
  simpa only [fun x : Γ => Equiv.sum_comp e (fun y =>
    (T (e x) : ℂ) * T y * ∏ i ∈ s, basis (l i) (b (e x) i) (b y i))] using h

theorem Positive.support {P : Ω → Prop} [DecidablePred P]
    (p : Positive b T s) (test : ∀ x, T x = if P x then 1 else 0) :
    Positive (fun x : Subtype P => b x.val) (fun _ => 1) s := by
  intro l
  convert p l using 1
  unfold moment
  rw [← Finset.sum_subtype (univ.filter P) (fun x => by simp) (fun x =>
    ∑ y : Subtype P, ((1:ℝ) : ℂ) * ((1:ℝ) : ℂ) *
      ∏ i ∈ s, basis (l i) (b x i) (b y.val i))]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [test]
  by_cases hx : P x
  · rw [ite_eq_left hx,ite_eq_left hx]
    rw [← Finset.sum_subtype (univ.filter P) (fun y => by simp) (fun y =>
      ((1:ℝ) : ℂ) * ((1:ℝ) : ℂ) * ∏ i ∈ s, basis (l i) (b x i) (b y i))]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [test]
    split <;> simp
  · simp [hx]

theorem Positive.weights (p : Positive b T s) (g : ι → Bool → ℝ)
    (nn : ∀ i u, 0 ≤ g i u) {d : Finset ι} (sub : d ⊆ s) :
    Positive b (fun x => T x * ∏ i ∈ d, g i (b x i)) s := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using p
  | @insert i d hi ih =>
    obtain ⟨mem,le⟩ := insert_subset_iff.mp sub
    convert (ih le).weight mem (g i) (nn i) using 1
    funext x
    rw [prod_insert hi,mul_comm (g i _),mul_assoc]

theorem Positive.exponential (p : Positive b T s) (g : ι → Bool → ℝ)
    {d : Finset ι} (sub : d ⊆ s) :
    Positive b (fun x => T x * Real.exp (∑ i ∈ d, g i (b x i))) s := by
  simp_rw [Real.exp_sum]
  exact p.weights _ (fun _ _ => (Real.exp_pos _).le) sub

end
end DiamondDimerizationEntropy.Replica
