module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairSky.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairDart
public import DiamondDimerizationEntropy.GridErase
import Mathlib.Tactic.FinCases

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

def sky (k : ℤ) (x : Dart) : Prop := k < (endAt diamond x.2 x.1).1.2.2

def upDart (x : Cell) : Dart := ((x,3),true)

theorem cross_iff (k : ℤ) (x : Dart) :
    sky k x ∧ ¬sky k (rev x) ↔ x = upDart x.1.1 ∧ x.1.1.2.2 = k := by
  rcases x with ⟨⟨p,i⟩,t⟩
  cases t <;> fin_cases i <;> simp [sky,rev,upDart,endAt,diamond,dst,off,e1,e2,e3] <;> omega

theorem sky_turn (D : Finset Cell) {q : Double} {d : Labels} (r : Routing diamond D q d)
    (k : ℤ) (x : Dart) : sky k (rev (turn diamond D r x)) ↔ sky k x := by
  simp only [sky,rev,turn_apply,advance,Bool.not_not,arc_end]

theorem pow_near (D : Finset Cell) {q : Double} {d : Labels} (r : Routing diamond D q d)
    (n : ℕ) (x : Dart) : (((turn diamond D r)^n) x).1.1 ∈ cube x.1.1 (2*n) := by
  induction n with
  | zero => simp [mem_cube]
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Nat.mul_succ]
    exact cube_ball ih (turn_near diamond D r _)

theorem sky_socket {k : ℤ} {v : Node} (h : k < v.1.2.2) (i : Fin 4) :
    k ≤ (socket diamond v i).1.2.2 := by
  rcases v with ⟨p,t⟩
  change k < p.2.2 at h
  cases t <;> fin_cases i <;> simp [socket,diamond,src,off,e1,e2,e3] <;> omega

end DiamondDimerizationEntropy.PairGraph
