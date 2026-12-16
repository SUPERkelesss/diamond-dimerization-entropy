module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairDart.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairArc
public import DiamondDimerizationEntropy.PairLevel
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

abbrev Dart := Wire × Bool

def rev (x : Dart) : Dart := (x.1,!x.2)

@[simp] theorem rev_rev (x : Dart) : rev (rev x) = x := by simp [rev]

variable (σ : Stack) (D : Finset Cell)

def advance (q : Double) (d : Labels) (x : Dart) : Dart :=
  (arc σ D q d x.2 x.1,!x.2)

variable {q : Double} {d : Labels} (r : Routing σ D q d)
include r

private theorem back (x : Dart) :
    advance σ D q d (rev (advance σ D q d x)) = rev x := by
  simp only [advance,rev,Bool.not_not,r.inv σ D _ _]

def turn (r : Routing σ D q d) : Equiv.Perm Dart where
  toFun := advance σ D q d
  invFun := rev ∘ advance σ D q d ∘ rev
  left_inv x := by simp only [Function.comp_apply,back σ D r,rev_rev]
  right_inv x := by simp only [Function.comp_apply,back σ D r,rev_rev]

theorem turn_apply (x : Dart) : turn σ D r x = advance σ D q d x := rfl

theorem reverse_turn (x : Dart) : turn σ D r (rev (turn σ D r x)) = rev x :=
  back σ D r x

theorem reverse_pow (n : ℕ) (x : Dart) :
    ((turn σ D r)^n) (rev (((turn σ D r)^n) x)) = rev x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    nth_rw 1 [pow_succ']
    rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,ih,reverse_turn]

theorem turn_active (x : Dart) : q (turn σ D r x).1 = 1 ↔ q x.1 = 1 := by
  change q (arc σ D q d x.2 x.1) = 1 ↔ _
  by_cases he : arc σ D q d x.2 x.1 = x.1
  · rw [he]
  have hn : arc σ D q d x.2 (arc σ D q d x.2 x.1) ≠ arc σ D q d x.2 x.1 := by
    rw [r.inv σ D _ _]
    exact Ne.symm he
  exact iff_of_true ((r.moves σ D _ _).mp hn).2 ((r.moves σ D _ _).mp he).2

theorem turn_near (x : Dart) : (turn σ D r x).1.1 ∈ cube x.1.1 2 := by
  have near (e : Wire) : (endAt σ x.2 e).1 ∈ cube e.1 1 := by
    cases h : x.2
    · simp [endAt,mem_cube]
    exact dst_mem σ _ _
  have he := near (arc σ D q d x.2 x.1)
  rw [arc_end] at he
  exact cube_step (near x.1) (symm_mem_cube he)

end
end DiamondDimerizationEntropy.PairGraph
