module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SurfaceBracket.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SurfaceAssembly
public import DiamondDimerizationEntropy.SurfaceEnsemble

/-! Finite-prism bounds. In the ratio between the weighted and
unweighted counts the logarithm of the exterior count cancels exactly.
The upper bound imposes no constraint at the outer sides or the top. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SurfaceBlocks
open Grid3 GridIce PairGraph Finset Real Replica Filter
noncomputable section

def GoodSize (d : ℕ) (ε : ℝ) :=
  ∀ F : Field d, FeasibleBlock F → ∃ L : Cost d,
    logBlock L ≤ vol d * (entropy (blockMean F) + ε) + L F

theorem good_sizes {ε : ℝ} (he : 0 < ε) : ∀ᶠ d in atTop, GoodSize d ε :=
  uniform_upper he

namespace Assembly
variable {I E K J : Type} {d : ℕ} [Fintype E] (B : Assembly d I E K J)

theorem active_bounds (x : Sample d I E) : 0 ≤ B.active x ∧ B.active x ≤ 1 := by
  have hh (j : J) : 0 ≤ cross (B.bit x (B.u j)) (B.bit x (B.v j)) ∧
      cross (B.bit x (B.u j)) (B.bit x (B.v j)) ≤ 1 := by
    unfold cross; split <;> norm_num
  exact ⟨prod_nonneg fun j _ => (hh j).1,
    (prod_le_prod₀ (fun j _ => (hh j).1) (fun j _ => (hh j).2)).trans_eq prod_const_one⟩

theorem internal_of_active {x : Sample d I E} (h : B.active x ≠ 0) :
    B.Internal (values x.2) := by
  intro j hj hz
  have ne : B.bit x (B.u j) ≠ B.bit x (B.v j) := by
    intro e
    exact h (prod_eq_zero hj (show cross (B.bit x (B.u j)) (B.bit x (B.v j)) = 0
      from ite_eq_left e))
  have eq := B.decompose j hj x
  rw [hz,add_zero] at eq
  rw [← eq]
  cases a : B.bit x (B.u j) <;> cases b : B.bit x (B.v j) <;>
    rw [a,b] at ne <;> first | exact (ne rfl).elim | norm_num [Replica.defect]

variable [Fintype I] [DecidableEq I] [Nonempty E]

theorem upper_prices {A : Score d I} (p : B.cert A) :
    ∃ F, Feasible F ∧ B.Internal F ∧ ∀ L : I → Cost d,
      log (B.Z A) ≤ log (Fintype.card E) + (∑ i, (logBlock (L i) - L i (F i))) + A F := by
  obtain ⟨r,hr,one,valid,ineq⟩ := ensemble (fun x : Sample d I E => values x.2) A
    B.active B.active_bounds rfl (B.positive p)
  let F := ∑ o : Sample d I E, r o • values o.2
  refine ⟨F,averaged_feasible Prod.snd hr one,?_,?_⟩
  · intro j hj hz
    have van (x : Sample d I E) : r x * (B.diff j (values x.2) - B.diff j (half d I)) = 0 := by
      by_cases he : B.active x = 0
      · rw [valid x he,zero_mul]
      rw [← map_sub,B.internal_of_active he j hj hz,mul_zero]
    have a := sum_eq_zero (s := univ) (fun x _ => van x)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul] at a
    simp only [F,map_sub,map_sum,map_smul,smul_eq_mul,a]
  intro L
  have pe : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have le : ∑ x : Sample d I E, exp (separate L (values x.2)) ≤
      exp (log (Fintype.card E) + ∑ i, logBlock (L i)) := by
    rw [Fintype.sum_prod_type,exp_add,exp_log pe]
    simp only [product,sum_const,card_univ,nsmul_eq_mul,le_refl]
  have h : log (B.Z A) + separate L F ≤
      (log (Fintype.card E) + ∑ i, logBlock (L i)) + A F :=
    ineq (separate L) _ le
  rw [separate_apply] at h
  rw [sum_sub_distrib]
  linarith only [h]

def error (ε : ℝ) := B.loss + ∑ _i : I, vol d * ε

def value (A : Score d I) := log (B.Z A) - log (B.Z 0)

def penalty (F : Fields d I) := ∑ i, vol d * (bulkP 0 - entropy (blockMean (F i)))

omit [DecidableEq I] [Nonempty E] in
theorem penalty_nonneg {F : Fields d I} (hf : Feasible F) :
    0 ≤ penalty F :=
  sum_nonneg fun i _ => mul_nonneg (vol_pos _).le (sub_nonneg.mpr (entropy_max (hf i).mean_mem))

theorem upper {ε : ℝ} (good : GoodSize d ε) {A : Score d I} (p : B.cert A) :
    ∃ F, Feasible F ∧ B.Internal F ∧
      log (B.Z A) ≤ B.background + A F - penalty F + ∑ _i : I, vol d * ε := by
  obtain ⟨F,hf,hi,hL⟩ := B.upper_prices p
  choose L h using fun i => good (F i) (hf i)
  refine ⟨F,hf,hi,(hL L).trans ?_⟩
  have q := sum_le_sum (s := univ) (fun i _ => sub_le_iff_le_add.mpr (h i))
  simp only [mul_add,sum_add_distrib,sum_sub_distrib] at q
  simp only [penalty,background,mul_sub,sum_sub_distrib]
  linarith only [q]

theorem upper_value {ε : ℝ} (good : GoodSize d ε) {A : Score d I} (p : B.cert A)
    (zero : B.cert 0) :
    ∃ F, Feasible F ∧ B.Internal F ∧ B.value A ≤ A F - penalty F + B.error ε := by
  obtain ⟨F,hf,hi,le⟩ := B.upper good p
  have lo := B.lower half_rate (fun _ _ => by rw [sub_self,map_zero]) zero
  refine ⟨F,hf,hi,?_⟩
  unfold background at le
  simp only [LinearMap.zero_apply] at lo
  unfold value error
  linarith only [lo,le]

theorem lower_value {ε : ℝ} (good : GoodSize d ε) {A : Score d I}
    (p : B.cert A) (zero : B.cert 0) {F : Fields d I} {H : I → ℝ} (h : Rate F H)
    (c : B.Closed F) :
    A F - (∑ i, (vol d * bulkP 0 - H i)) - B.error ε ≤ B.value A := by
  obtain ⟨G,hg,_,le⟩ := B.upper good zero
  have lo := B.lower h c p
  simp only [background,LinearMap.zero_apply] at le
  rw [sum_sub_distrib,value,error]
  linarith only [lo,le,penalty_nonneg hg]

end Assembly
end
end DiamondDimerizationEntropy.SurfaceBlocks
