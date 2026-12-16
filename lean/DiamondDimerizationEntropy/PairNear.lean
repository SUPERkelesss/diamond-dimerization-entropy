module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairNear.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairSky
public import DiamondDimerizationEntropy.PairPolicy
public import DiamondDimerizationEntropy.PairVertical

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail Finset

variable (D : Finset Cell) {z w : Pair} (r : Routing diamond D z.level z.d)
  (s : Routing diamond D w.level w.d) {o : Cell} {R M : ℕ}

private theorem near_turn (h : Near o M z w) {x : Dart} (hx : x.1.1 ∈ cube o R)
    (le : R+2 ≤ M) : turn diamond D r x = turn diamond D s x := by
  let v := endAt diamond x.2 x.1
  have hv : v.1 ∈ cube o (R+1) := by
    apply cube_step hx
    simp only [v,endAt]
    split
    · exact dst_mem _ _ _
    · simp [mem_cube]
  have eq : row diamond z.level v = row diamond w.level v := by
    funext i
    apply h.1
    apply cube_mono o le
    apply cube_step hv
    simp only [socket]
    split
    · exact src_mem _ _ _
    · simp [mem_cube]
  have label := h.2 v (cube_mono o (by omega : R+1 ≤ M) hv)
  unfold v at eq label
  simp only [turn_apply,advance,arc,eq,label]

theorem near_pow (h : Near o M z w) {x : Dart} (hx : x.1.1 ∈ cube o R)
    {n : ℕ} (le : R+2*n+2 ≤ M) :
    ((turn diamond D r)^n) x = ((turn diamond D s)^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih (by omega)]
    exact near_turn D r s h (cube_ball hx (pow_near D s n x)) (by omega)

private theorem backward {q : Double} {d : Labels} (a : Routing diamond D q d)
    (i : ℕ) (x : Dart) :
    ((turn diamond D a)⁻¹^i) x = rev (((turn diamond D a)^i) (rev x)) := by
  apply ((turn diamond D a)^i).injective
  rw [reverse_pow,rev_rev,inv_pow]
  simp

theorem near_smooth (h : Near o M z w) {x : Dart} (hx : x.1.1 ∈ cube o R)
    {n : ℕ} (le : R+4*n+4 ≤ M) :
    smooth (turn diamond D r) (rise z.level) n x =
      smooth (turn diamond D s) (rise w.level) n x := by
  unfold smooth avg
  refine congrArg (· / (n:ℝ)) (sum_congr rfl fun i hi => ?_)
  refine congrArg (· / (n:ℝ)) (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hi hj
  have hx' : (rev x).1.1 ∈ cube o R := hx
  let y := rev (((turn diamond D s)^i) (rev x))
  have hy : y.1.1 ∈ cube o (R+2*i) := cube_ball hx' (pow_near D s i (rev x))
  rw [backward D r,backward D s,near_pow D r s h hx' (n := i) (by omega)]
  change rise z.level (((turn diamond D r)^j) y) = rise w.level (((turn diamond D s)^j) y)
  rw [near_pow D r s h hy (n := j) (by omega)]
  have hb := cube_ball hy (pow_near D s j y)
  unfold rise
  rw [h.1 _ (cube_mono o (by omega : R+2*i+2*j ≤ M) hb)]

end DiamondDimerizationEntropy.PairGraph
