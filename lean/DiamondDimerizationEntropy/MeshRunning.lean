module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshRunning.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshUnits

/-! Translation and running averages on a finite abelian group.
The pointwise slope after averaging is controlled by amplitude,
and the integrated approximation error by the mean slope. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {f : G → ℝ} {C : ℝ} {l : ℕ}

def slide (x : G) (f : G → ℝ) (p : G) := f (p+x)

def running (l : ℕ) (x : G) (f : G → ℝ) (p : G) := 𝔼 i ∈ range l, f (p + i • x)

theorem slide_swap (x y : G) (f : G → ℝ) : slide x (slide y f) = slide y (slide x f) := by
  funext p
  exact congrArg f (add_right_comm _ _ _)

theorem slide_running (l : ℕ) (x y : G) (f : G → ℝ) :
    slide y (running l x f) = running l x (slide y f) := by
  funext p
  exact expect_congr rfl fun i _ => congrArg f (add_right_comm _ _ _)

theorem running_comm (l m : ℕ) (x y : G) (f : G → ℝ) :
    running l x (running m y f) = running m y (running l x f) := by
  funext p
  unfold running
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => congrArg f (add_right_comm _ _ _)

theorem running_bound (hl : 0 < l) (x : G) (h : ∀ p, |f p| ≤ C) (p : G) :
    |running l x f p| ≤ C :=
  (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr hl.ne') (fun _ _ => h _))

theorem running_step (hl : 0 < l) (x : G) (h : ∀ p, |f p| ≤ C) (p : G) :
    |running l x f (p+x) - running l x f p| ≤ 2*C/l := by
  have e : ∑ i ∈ range l, (f (p+x+i • x)-f (p+i • x)) = f (p+l • x) - f p := by
    have t := sum_range_sub (fun i => f (p+i • x)) l
    simpa only [succ_nsmul,← add_assoc,zero_smul,add_zero,add_right_comm p x] using t
  rw [running,running,← expect_sub_distrib,expect_eq_sum_div_card,e,card_range,abs_div,
    abs_of_pos (Nat.cast_pos.mpr hl : 0 < (l:ℝ))]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add (h _) (h _)).trans_eq (by ring))) (by positivity)

variable [Fintype G]

theorem slide_mean (x : G) (f : G → ℝ) : (𝔼 p, f (p+x)) = 𝔼 p, f p :=
  Fintype.expect_equiv (Equiv.addRight x) _ _ (fun _ => rfl)

theorem slide_gap (x : G) (f g : G → ℝ) : gap (slide x f) (slide x g) = gap f g :=
  slide_mean x (fun p => |f p-g p|)

theorem slide_steps (x : G) (f : G → ℝ) (n : ℕ) :
    gap (slide (n • x) f) f ≤ n*gap (slide x f) f := by
  induction n with
  | zero => simp [gap,slide]
  | succ n ih =>
    have e : slide ((n+1) • x) f = slide (n • x) (slide x f) := by
      funext p
      simp [slide,succ_nsmul,add_assoc]
    rw [e,Nat.cast_succ,add_mul,one_mul,add_comm (_*gap _ _)]
    exact (gap_triangle _ (slide (n • x) f) _).trans
      (add_le_add (slide_gap _ _ _).le ih)

theorem running_gap (hl : 0 < l) (x : G) (f : G → ℝ) :
    gap (running l x f) f ≤ l*gap (slide x f) f := by
  have ne := nonempty_range_iff.mpr hl.ne'
  have h (p : G) : |running l x f p-f p| ≤ 𝔼 i ∈ range l, |f (p+i • x)-f p| := by
    simpa only [running,expect_sub_distrib,expect_const ne] using
      abs_expect_le (range l) (fun i => f (p+i • x)-f p)
  refine (expect_le_expect (fun p _ => h p)).trans ?_
  rw [expect_comm]
  exact expect_le ne fun i hi => (slide_steps x f i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) (gap_nonneg _ _))

end
end DiamondDimerizationEntropy.Mesh
