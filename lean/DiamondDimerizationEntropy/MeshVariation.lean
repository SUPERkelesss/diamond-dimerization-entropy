module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshVariation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshRunning

/-! Bounded variation tests permit actual jumps at block edges.
The constants control the integrated slope in each coordinate. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {f g : G → ℝ}
  {C D : ℝ} {N : ℕ}

/-- Amplitude and mean variation, measured in macroscopic units. -/
structure Budget (N : ℕ) (x y : G) (C : ℝ) (f : G → ℝ) : Prop where
  size : ∀ p, |f p| ≤ C
  var : ∀ v, v = x ∨ v = y → N * gap (slide v f) f ≤ C

theorem Budget.mono (a : Budget N x y C f) (h : C ≤ D) : Budget N x y D f :=
  ⟨fun p => (a.size p).trans h,fun v hv => (a.var v hv).trans h⟩

theorem Budget.add (a : Budget N x y C f) (b : Budget N x y D g) :
    Budget N x y (C+D) (f+g) := by
  refine ⟨fun p => (abs_add_le _ _).trans (add_le_add (a.size p) (b.size p)),?_⟩
  intro v hv
  refine le_trans ?_ (add_le_add (a.var v hv) (b.var v hv))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [gap,← expect_add_distrib,slide,Pi.add_apply]
  exact expect_le_expect fun p _ => by rw [add_sub_add_comm]; exact abs_add_le _ _

theorem Budget.scale (a : Budget N x y C f) (r : ℝ) :
    Budget N x y (|r| * C) (fun p => r*f p) := by
  refine ⟨fun p => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (a.size p) (abs_nonneg _),?_⟩
  intro v hv
  simp only [gap,slide,← mul_sub,abs_mul,← mul_expect]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.var _ hv) (abs_nonneg _)

theorem Budget.shift (a : Budget N x y C f) (p : G) : Budget N x y C (slide p f) :=
  ⟨fun _ => a.size _,fun v hv => by rw [slide_swap v,slide_gap]; exact a.var v hv⟩

theorem Budget.max (a : Budget N x y C f) (b : Budget N x y D g) :
    Budget N x y (C+D) (f ⊔ g) := by
  have c := (abs_nonneg _).trans (a.size 0)
  have d := (abs_nonneg _).trans (b.size 0)
  constructor
  · intro p
    rw [Pi.sup_apply,max_def]
    split
    · exact (b.size p).trans (le_add_of_nonneg_left c)
    exact (a.size p).trans (le_add_of_nonneg_right d)
  intro v hv
  refine le_trans ?_ (add_le_add (a.var v hv) (b.var v hv))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [gap,← expect_add_distrib,slide,Pi.sup_apply]
  exact expect_le_expect fun p _ => sup_contract (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))

def polish (l : ℕ) (x y : G) (f : G → ℝ) := running l x (running l y f)

theorem polish_error {l : ℕ} (hl : 0 < l) (a : Budget N x y C f) :
    N*gap (polish l x y f) f ≤ 2*l*C := by
  have e : gap (running l x (running l y f)) (running l x f) ≤ gap (running l y f) f := by
    unfold gap
    simp only [running,← expect_sub_distrib]
    refine (expect_le_expect fun p _ => abs_expect_le _ _).trans ?_
    rw [expect_comm]
    exact expect_le (nonempty_range_iff.mpr hl.ne') fun i _ =>
      (slide_gap (i • x) (running l y f) f).le
  have b := (gap_triangle (polish l x y f) (running l x f) f).trans
    (add_le_add (e.trans (running_gap hl y f)) (running_gap hl x f))
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left (a.var x (.inl rfl)) (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_left (a.var y (.inr rfl)) (Nat.cast_nonneg (α := ℝ) l)]

end
end DiamondDimerizationEntropy.Mesh
