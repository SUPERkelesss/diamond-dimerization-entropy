module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridIndex.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridNodes

/-! Half-open cells and their integrals. These equalities include the exact mesh normalizations. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

def ix (N : ℕ) (x : ℝ) := ⌊x*N⌋₊

theorem ix_meas (N : ℕ) : Measurable (ix N) :=
  (show Monotone (ix N) from fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg _))).measurable

theorem coord_le (N i : ℕ) : 0 ≤ coord N i := by unfold coord; positivity

theorem coord_mono (N : ℕ) : Monotone (coord N) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem coord_one (N : ℕ) [NeZero N] : coord N N = 1 := div_self (res_pos N).ne'

theorem coord_multiple (N : ℕ) [NeZero N] (i : ℕ) : coord N (i*N) = i := by
  rw [coord,Nat.cast_mul,mul_div_cancel_right₀ _ (res_pos N).ne']

theorem ix_lt {x : ℝ} (e : x ∈ Set.Ico 0 (coord N i)) : ix N x < i := by
  rw [ix,Nat.floor_lt (mul_nonneg e.1 (res_pos N).le)]
  exact (lt_div_iff₀ (res_pos N)).mp e.2

theorem ix_cell (N : ℕ) [NeZero N] {x : ℝ} (h : 0 ≤ x) :
    x ∈ Set.Ico (coord N (ix N x)) (coord N (ix N x + 1)) := by
  refine ⟨(div_le_iff₀ (res_pos N)).mpr (Nat.floor_le (mul_nonneg h (res_pos N).le)),?_⟩
  rw [coord,lt_div_iff₀ (res_pos N),Nat.cast_succ]
  exact Nat.lt_floor_add_one _

theorem ix_eq {x : ℝ} (e : x ∈ Set.Ico (coord N i) (coord N (i+1))) :
    ix N x = i := by
  have p := (coord_le _ _).trans e.1
  rw [ix,Nat.floor_eq_iff (mul_nonneg p (res_pos N).le)]
  refine ⟨(div_le_iff₀ (res_pos N)).mp e.1,?_⟩
  rw [← Nat.cast_succ]
  exact (lt_div_iff₀ (res_pos N)).mp e.2

theorem ix_integral (N : ℕ) [NeZero N] (f : ℕ → ℝ) (m : ℕ) :
    IntegrableOn (fun x => f (ix N x)) (Set.Ico 0 (coord N m)) ∧
      (∫ x in Set.Ico 0 (coord N m), f (ix N x)) = (∑ i ∈ range m, f i)/N := by
  induction m with
  | zero => simp [coord_zero]
  | succ m ih =>
    have e : Set.EqOn (fun _ => f m) (fun x => f (ix N x))
        (Set.Ico (coord N m) (coord N (m+1))) := fun _ h => (congrArg f (ix_eq h)).symm
    have u : IntegrableOn (fun x => f (ix N x)) (Set.Ico (coord N m) (coord N (m+1))) :=
      (integrableOn_const ((measure_mono Set.Ico_subset_Icc_self).trans_lt
        isCompact_Icc.measure_lt_top).ne).congr_fun e measurableSet_Ico
    have d : Disjoint (Set.Ico 0 (coord N m)) (Set.Ico (coord N m) (coord N (m+1))) :=
      Set.disjoint_left.mpr fun _ l r => l.2.not_ge r.1
    have l := coord_mono N (Nat.le_succ m)
    rw [← Set.Ico_union_Ico_eq_Ico (coord_le N m) l]
    refine ⟨ih.1.union u,?_⟩
    rw [setIntegral_union d measurableSet_Ico ih.1 u,ih.2,
      setIntegral_congr_fun measurableSet_Ico e.symm,setIntegral_const,
      Real.volume_real_Ico_of_le l,coord_step,smul_eq_mul,sum_range_succ,add_div]
    ring

theorem ix_mean (N : ℕ) [NeZero N] (f : ℕ → ℝ) :
    (∫ x in Set.Ico (0:ℝ) 1, f (ix N x)) = 𝔼 i ∈ range N, f i := by
  rw [← coord_one N,(ix_integral N f N).2,expect_eq_sum_div_card,card_range]

end
end DiamondDimerizationEntropy.ScalarGrid
