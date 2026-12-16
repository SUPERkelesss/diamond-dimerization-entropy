module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaSubmod.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaReturns

/-! Submodularity for the whole vector of exposed port prices. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset Real
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
  {b : Ω → ι → Bool} {s : Finset ι}

private theorem assemble {E : Type} [AddCommGroup E] {P : E → ℝ}
    {A : Finset ι} {u : ι → E} {v : E}
    (p : ∀ i ∈ A, ∀ z, P (z+u i+v) + P z ≤ P (z+u i) + P (z+v)) (z : E) :
    P (z+(∑ i ∈ A, u i)+v) + P z ≤ P (z+∑ i ∈ A, u i) + P (z+v) := by
  induction A using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert i A hi ih =>
    rw [sum_insert hi,add_comm (u i),← add_assoc]
    have a := ih (fun j hj => p j (mem_insert_of_mem hj))
    have e := p i (mem_insert_self i A) (z+∑ j ∈ A, u j)
    linarith only [a,e]

theorem Positive.groups (p : Positive b (fun _ => 1) s) {A B : Finset ι} (hA : A ⊆ s)
    (hB : B ⊆ s) (d : Disjoint A B) {u v : ι → ℝ}
    (hu : ∀ i ∈ A, 0 ≤ u i) (hv : ∀ i ∈ B, 0 ≤ v i) (g : ι → ℝ) :
    let U : ι → ℝ := ∑ i ∈ A, Pi.single i (u i)
    let V : ι → ℝ := ∑ i ∈ B, Pi.single i (v i)
    priceAt b s (g+U+V) + priceAt b s g ≤ priceAt b s (g+U) + priceAt b s (g+V) := by
  apply assemble
  intro i hi z
  rw [add_right_comm z]
  conv_rhs => rw [add_comm]
  apply assemble
  intro j hj f
  exact p.pair (hB hj) (hA hi) (fun e => disjoint_left.mp d hi (e ▸ hj))
    (hv j hj) (hu i hi) f

omit [DecidableEq ι] [Nonempty Ω] in
theorem priceAt_congr (b : Ω → ι → Bool) {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) :
    priceAt b s f = priceAt b s g := by
  unfold priceAt massAt tiltBy
  congr 1
  exact sum_congr rfl fun _ _ => congrArg exp (sum_congr rfl fun i hi => by rw [h i hi])

private theorem cap_sum (f g : ι → ℝ) (i : ι) (hi : i ∈ s) :
    ((f ⊓ g) + ∑ j ∈ s.filter (fun j => g j < f j), Pi.single j (f j-g j)) i = f i := by
  rw [Pi.add_apply,Pi.inf_apply,Finset.sum_apply,sum_filter,sum_eq_single_of_mem i hi]
  · by_cases h : g i < f i
    · simp [h,min_eq_right h.le]
    simp [h,min_eq_left (le_of_not_gt h)]
  exact fun j _ ne => by simp [Pi.single_eq_of_ne ne.symm]

omit [DecidableEq ι] in
theorem Positive.submod (p : Positive b (fun _ => 1) s) (f g : ι → ℝ) :
    priceAt b s (f ⊓ g) + priceAt b s (f ⊔ g) ≤ priceAt b s f + priceAt b s g := by
  classical
  let A := s.filter (fun j => g j < f j)
  let B := s.filter (fun j => f j < g j)
  let U : ι → ℝ := ∑ i ∈ A, Pi.single i (f i-g i)
  let V : ι → ℝ := ∑ i ∈ B, Pi.single i (g i-f i)
  have d : Disjoint A B := disjoint_left.mpr fun i a b =>
    (mem_filter.mp a).2.not_ge (mem_filter.mp b).2.le
  have hf (i) (hi : i ∈ s) : ((f ⊓ g) + U) i = f i := cap_sum f g _ hi
  have hg (i) (hi : i ∈ s) : ((f ⊓ g) + V) i = g i := by rw [inf_comm]; exact cap_sum g f _ hi
  have he (i) (hi : i ∈ s) : ((f ⊓ g) + U + V) i = (f ⊔ g) i := by
    rw [Pi.add_apply,hf i hi,Pi.sup_apply]
    have h := hg i hi
    rw [Pi.add_apply,Pi.inf_apply] at h
    linarith only [h,min_add_max (f i) (g i)]
  rw [← priceAt_congr b he,← priceAt_congr b hf,← priceAt_congr b hg,add_comm]
  exact p.groups (filter_subset _ _) (filter_subset _ _) d
    (u := fun i => f i - g i) (v := fun i => g i - f i)
    (fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le)
    (fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le) _

end
end DiamondDimerizationEntropy.Replica
