module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshOscillation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshTile

/-! A Lipschitz test cannot distinguish two mark fields with identical
averages on all the raw tiles, up to the tile oscillation of the test.
We keep the estimate separate on each signed band. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset OpenRouting Prism
open PairGraph (Tilt domain vol)
open scoped BigOperators
noncomputable section

variable {T R d : ℕ} {σ : ℕ → Bool}

def unitIndex (t : Fin T) (i : Fin R × Fin R) : Index T R := (t,i)

theorem band_sum (σ : ℕ → Bool) (t : Fin T) (R d : ℕ) (f : ℕ → Raw → ℝ) :
    ∑ k ∈ strip d t.val, ∑ p ∈ square (R*width d), f k p =
      ∑ i : Fin R × Fin R, ∑ u : Tile d,
        f (level (unitIndex t i) u) (pos σ (unitIndex t i) u) := by
  let g := fun k p => if k ∈ strip d t.val then f k p else 0
  have e := total_tiles σ T R d g
  rw [total,strip_sum,Fintype.sum_prod_type] at e
  have eq (j : Fin T) (i : Fin R × Fin R) (u : Tile d) :
      level (j,i) u ∈ strip d t.val ↔ j = t := by
    rw [strip_iff,strip_iff.mp (strip_level (j,i) u)]
    exact Fin.ext_iff.symm
  have dis (j : ℕ) (k : ℕ) (hk : k ∈ strip d j) (h : j ≠ t.val) : k ∉ strip d t.val :=
    fun m => h ((strip_iff.mp hk).symm.trans (strip_iff.mp m))
  rw [sum_eq_single_of_mem t.val (mem_range.mpr t.isLt),
    sum_eq_single_of_mem t (mem_univ _)] at e
  · refine (sum_congr rfl fun k hk => sum_congr rfl fun p _ =>
      (show f k p = g k p from (ite_eq_left hk).symm)).trans (e.trans ?_)
    simp only [g,eq,ite_true,unitIndex]
  · intro j _ hj
    simp [g,eq,hj]
  intro j _ hj
  exact sum_eq_zero fun k hk => sum_eq_zero fun p _ => ite_eq_right (dis j k hk hj)

private theorem cancel {ι : Type} [Fintype ι] (ne : (univ : Finset ι).Nonempty)
    (w a b : ι → ℝ) {δ : ℝ} (hw : ∀ i j, |w i - w j| ≤ δ)
    (ha : ∀ i, |a i-b i| ≤ 1) (sum : ∑ i, (a i-b i) = 0) :
    |∑ i, w i*(a i-b i)| ≤ ∑ _i : ι, δ := by
  obtain ⟨i,_⟩ := ne
  have eq : ∑ j, w j*(a j-b j) = ∑ j, (w j-w i)*(a j-b j) := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,sum,mul_zero,sub_zero]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ha j)).trans (hw j i)

theorem tile_test {A : Rows} {B : ℕ → Raw → Tilt}
    (a : Valid σ (T*width d) (R*width d) A)
    (b : Averaged σ T R d A B) (t : Fin T) (j : Fin 4)
    (w : ℕ → Raw → ℝ) {δ : ℝ}
    (hw : ∀ (i : Index T R) (u v : Tile d),
      |w (level i u) (pos σ i u) - w (level i v) (pos σ i v)| ≤ δ) :
    |∑ k ∈ strip d t.val, ∑ p ∈ square (R*width d),
      w k p * (A k p false j - B k p j)| ≤
        ∑ _k ∈ strip d t.val, ∑ _p ∈ square (R*width d), δ := by
  rw [band_sum σ t,band_sum σ t]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  let n := unitIndex t i
  refine cancel (tile_ne d) (fun u => w (level n u) (pos σ n u))
    (fun u => A (level n u) (pos σ n u) false j)
    (fun u => B (level n u) (pos σ n u) j) (hw n) ?_ ?_
  · intro u
    have x := (a.ok _ (level_lt n u) _ (pos_mem σ n u) false).1 j
    have y := (b.mem a (level_lt n u) (pos_mem σ n u)).1 j
    rw [abs_le]
    constructor <;> linarith
  simp only [sum_sub_distrib,b.mean n,expect_apply,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_mul_expect,sub_self]

end
end DiamondDimerizationEntropy.Mesh
