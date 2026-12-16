module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairNoise.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairPolicy
public import DiamondDimerizationEntropy.GridErase

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def noise (m : ℕ) (F : Wire → ℝ) (x : Cell) :=
  ∑ i : Fin 4, |(∑ y ∈ cube 0 m, F (x+y,i))/((2*(m:ℝ)+1)^3)|

def fluct (m : ℕ) (a : Tilt) (q : Double) := noise m (load q - profile a)

def mass (m : ℕ) (a : Tilt) (q : Double) (R : ℕ) (o : Cell) :=
  ∑ x ∈ cube o (2*R), fluct m a q x

theorem noise_nn (m : ℕ) (F : Wire → ℝ) (x : Cell) : 0 ≤ noise m F x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem fluct_nn (m : ℕ) (a : Tilt) (q : Double) (x : Cell) : 0 ≤ fluct m a q x :=
  noise_nn m _ x

theorem mass_nn (m : ℕ) (a : Tilt) (q : Double) (R : ℕ) (o : Cell) :
    0 ≤ mass m a q R o := sum_nonneg fun x _ => fluct_nn m a q x

theorem noise_add (m : ℕ) (F G : Wire → ℝ) (x : Cell) :
    noise m (F+G) x ≤ noise m F x + noise m G x := by
  unfold noise
  simp only [Pi.add_apply,sum_add_distrib,add_div]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact abs_add_le _ _

theorem near_mass {o : Cell} {M : ℕ} {z w : Pair} (t : Near o M z w)
    (m : ℕ) (a : Tilt) (R : ℕ) (le : 2*R+m ≤ M) :
    mass m a z.level R o = mass m a w.level R o := by
  refine sum_congr rfl ?_
  intro x hx
  unfold fluct noise
  refine sum_congr rfl fun i _ => ?_
  congr 2
  refine sum_congr rfl fun y hy => ?_
  have p : x+y ∈ cube x m := by
    simp only [mem_cube,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
      sub_zero,add_sub_cancel_left] at hy ⊢
    exact hy
  simp only [Pi.sub_apply,load,t.1 (x+y,i) (cube_mono o le (cube_ball hx p))]

theorem quiet_noise {T U : Finset Cell} {F : Wire → ℝ} {m : ℕ} {B : ℝ}
    (sub : T ⊆ U) (h : ∑ x ∈ U, noise m F x ≤ B) :
    Quiet diamond T m B F := by
  intro i
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => noise_nn m F x)).trans h)
  apply sum_le_sum
  intro x _
  by_cases he : true = i.1
  · simp only [osc,diamond,he,ite_true]
    exact single_le_sum (f := fun j : Fin 4 =>
      |(∑ y ∈ cube 0 m, F (x+y,j))/((2*(m:ℝ)+1)^3)|)
      (fun _ _ => abs_nonneg _) (mem_univ i.2)
  simpa [osc,diamond,he] using noise_nn m F x

theorem level_feasible (D : Finset Cell) {q : Double} (h : Balanced diamond D q) :
    Feasible diamond D 2 2 (load q) := by
  refine ⟨((balanced_iff diamond D q).mp h).1,fun e => ?_⟩
  unfold load
  have : (q e).val ≤ 2 := by omega
  exact ⟨by positivity,by exact_mod_cast this⟩

theorem level_integer (q : Double) (e : Wire) : ∃ z : ℤ, load q e = z :=
  ⟨(q e).val,by simp [load]⟩
end

end DiamondDimerizationEntropy.PairGraph
