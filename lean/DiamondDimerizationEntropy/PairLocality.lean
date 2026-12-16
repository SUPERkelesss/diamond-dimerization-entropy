module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairLocality.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairNear
public import DiamondDimerizationEntropy.PairCompare

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail

variable (D : Finset Cell) {z w : Pair} (r : Routing diamond D z.level z.d)
  (s : Routing diamond D w.level w.d) {o : Cell} {R M : ℕ}
  (h : Near o M z w) {x : Cell} (hx : x ∈ cube o R)
  {n : ℕ} (le : R+6*n+6 ≤ M)
include h hx le

theorem near_trace : traceFlux D r n x = traceFlux D s n x :=
  near_smooth D r s h (x := upDart x) (R := R) hx (by omega)

theorem near_defect : PairGraph.defect D r n x = PairGraph.defect D s n x := by
  have hu : (upDart x).1.1 ∈ cube o R := hx
  have f : flux diamond D r n (x,3) = flux diamond D s n (x,3) :=
    near_trace D r s h hx le
  unfold PairGraph.defect
  rw [f,near_pow D r s h hu (n := n) (by omega),
    near_smooth D r s h (cube_ball hu (pow_near D s n (upDart x))) (n := n) (by omega)]

theorem near_late (L : ℕ) : late D r L n x = late D s L n x := by
  have hu : (upDart x).1.1 ∈ cube o R := hx
  have same (t : ℕ) (ht : t < 2*n) : visits D r x t ↔ visits D s x t := by
    unfold visits Hit
    rw [near_pow D r s h hu (n := t) (by omega)]
    refine and_congr_left' (forall_congr' fun j => forall_congr' fun hj => ?_)
    rw [near_pow D r s h hu (n := j) (by omega)]
  have eq : (∃ t, L < t ∧ t < 2*n ∧ visits D r x t) ↔
      (∃ t, L < t ∧ t < 2*n ∧ visits D s x t) :=
    exists_congr fun t => and_congr_right fun _ => and_congr_right (same t)
  unfold late
  split
  · exact (ite_eq_left (eq.mp ‹_›)).symm
  · exact (ite_eq_right (eq.not.mp ‹_›)).symm

end DiamondDimerizationEntropy.PairGraph
