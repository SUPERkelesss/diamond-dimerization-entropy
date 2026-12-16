module

public import DiamondDimerizationEntropy.BlockPartition
/-! A version of GridMean for disjoint block averages. The translation
estimate is adapted from ice-residual-entropy/lean/IceEntropy/GridMean.lean.
An arbitrary cut selects the subfamily whose centres belong to it. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

theorem translated {S : Finset Cell} (q : Cell → ℝ) {c R : ℝ}
    (b : ∀ x, |q x| ≤ c) {m : ℕ}
    (h : ∀ d, d = e1 ∨ d = e2 ∨ d = e3 → ((side S d).card : ℝ) ≤ R)
    (y : Cell) (hy : y ∈ cube 0 m) :
    |(∑ x ∈ S, q x) - ∑ x ∈ S, q (x+y)| ≤ 6*m*R*c := by
  have hc := (abs_nonneg _).trans (b 0)
  let F := fun y : Cell => ∑ x ∈ S, q (x+y)
  have step (z d : Cell) (hd : d = e1 ∨ d = e2 ∨ d = e3) (i : ℤ) (hi : |i| ≤ m) :
      |F (i • d+z)-F z| ≤ 2*m*R*c := by
    have bi : |(i:ℝ)| ≤ m := by exact_mod_cast hi
    simp only [F,← add_assoc]
    refine (move_steps S d (fun x => q (x+z)) (fun x => b _) i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left bi (by positivity)) (h d hd)
        (by positivity) (by positivity)) hc
  have bound (y : Cell) (hy : y ∈ cube 0 m) : |F 0-F y| ≤ 6*m*R*c := by
    simp only [mem_cube,Prod.fst_zero,Prod.snd_zero,sub_zero] at hy
    have eq : y = y.1 • e1 + (y.2.1 • e2 + (y.2.2 • e3 + 0)) := by
      ext <;> simp [e1,e2,e3]
    have a := step (y.2.1 • e2 + (y.2.2 • e3 + 0)) e1 (.inl rfl) _ hy.1
    have b' := step (y.2.2 • e3 + 0) e2 (.inr (.inl rfl)) _ hy.2.1
    have c' := step 0 e3 (.inr (.inr rfl)) _ hy.2.2
    rw [abs_sub_comm,eq]
    refine (abs_sub_le _ _ _).trans ((add_le_add a
      ((abs_sub_le _ _ _).trans (add_le_add b' c'))).trans_eq ?_)
    ring
  simpa [F] using bound y hy

variable [Fintype I]

theorem selected {S : Finset Cell} (f : I → Cell) (inj : Function.Injective f)
    (q : Cell → ℝ) :
    (∑ x ∈ S, if x ∈ univ.image f then q x else 0) =
      ∑ i, if f i ∈ S then q (f i) else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,← filter_mem_eq_inter,sum_filter,
    sum_image inj.injOn]

namespace Partition
variable (B : Partition m d I)

omit [Fintype I] in
theorem each_shift (t : Tile d) : Function.Injective (fun i => B.center i + t.val) :=
  fun i j e => congrArg Prod.fst (B.inj (a₁:=(i,t)) (a₂:=(j,t)) e)

theorem slice {S : Finset Cell} (q : Cell → ℝ) {R : ℝ}
    (b : ∀ x, |q x| ≤ 1)
    (h : ∀ a, a = e1 ∨ a = e2 ∨ a = e3 → ((side S a).card : ℝ) ≤ R)
    (y : Tile d) :
    |(∑ i, if B.center i+y.val ∈ S then q (B.center i+y.val) else 0) -
      (∑ i, if B.center i ∈ S then q (B.center i+y.val) else 0)| ≤ 6*d*R := by
  let f := fun i => B.center i + y.val
  have inj : Function.Injective B.center :=
    fun i j e => B.each_shift y (congrArg (· + y.val) e)
  let w (x : Cell) := if x ∈ univ.image f then q x else 0
  have bw (x) : |w x| ≤ 1 := by unfold w; split; exact b _; norm_num
  have e (x : Cell) : w (x+y.val) =
      if x ∈ univ.image B.center then q (x+y.val) else 0 := by
    simp [w,f]
  have u := translated w bw h y.val y.property
  simp only [e,mul_one] at u
  rw [selected B.center inj (fun x => q (x+y.val))] at u
  rw [← selected f (B.each_shift y) q]
  exact u

theorem sampled {S : Finset Cell} (q : Cell → ℝ) {R : ℝ}
    (b : ∀ x, |q x| ≤ 1) (sub : S ⊆ cube 0 m)
    (h : ∀ a, a = e1 ∨ a = e2 ∨ a = e3 → ((side S a).card : ℝ) ≤ R) :
    |∑ x ∈ S, q x| ≤ (∑ i, |∑ y : Tile d, q (B.center i+y.val)|) + vol d * (6*d*R) := by
  have e : (∑ x ∈ S, q x) =
      ∑ y : Tile d, ∑ i, if B.center i+y.val ∈ S then q (B.center i+y.val) else 0 := by
    rw [sum_comm,← B.sum_eq (fun x => if x ∈ S then q x else 0),
      ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have u := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) (fun y _ => B.slice q b h y))
  rw [sum_sub_distrib,← e,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at u
  have tri := abs_sub_le (∑ x ∈ S, q x)
    (∑ y : Tile d, ∑ i, if B.center i ∈ S then q (B.center i+y.val) else 0) 0
  rw [sub_zero,sub_zero,add_comm] at tri
  refine tri.trans (add_le_add ?_ u)
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases v : B.center i ∈ S
  · simp [v]
  simp [v]

end Partition

end
end DiamondDimerizationEntropy.Blocks
