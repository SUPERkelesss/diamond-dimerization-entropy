module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsDemand.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsProbe
public import DiamondDimerizationEntropy.GibbsGradient
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def demand (N d : ℕ) (h : Tilt) (v : Bits → ℝ) :=
  (∑ o ∈ cube 0 (N-d), expectation diamond (cube 0 N) h (fun X => v (piece d o X))) /
    (vol d * vol N)

def deviation (N d : ℕ) (h a : Tilt) (i : Fin 4) :=
  (∑ o ∈ cube 0 (N-d), expectation diamond (cube 0 N) h
    (fun X => |empirical d (piece d o X) i - a i|)) / vol N

def windowSlope (N d : ℕ) (h : Tilt) (i : Fin 4) :=
  (∑ o ∈ cube 0 (N-d), expectation diamond (cube 0 N) h
    (fun X => empirical d (piece d o X) i)) / vol N

theorem demand_probe (N d : ℕ) (h a l : Tilt) (t : ℝ) (i : Fin 4) :
    demand N d h (probe d a l t i) = t * (deviation N d h a i +
      ∑ j, l j * (windowSlope N d h j - (vol (N-d)/vol N)*a j)) := by
  let A := fun v : Bits → ℝ => (∑ o ∈ cube 0 (N-d),
    expectation diamond (cube 0 N) h (fun X => v (piece d o X))) / vol N
  have mul (c : ℝ) (v : Bits → ℝ) : A (fun X => c*v X) = c*A v := by
    simp only [A,expectation,mul_left_comm _ c,← mul_sum,mul_div_assoc]
  have add (u v : Bits → ℝ) : A (fun X => u X+v X) = A u + A v := by
    simp only [A,expectation,mul_add,sum_add_distrib,add_div]
  have sub (v : Bits → ℝ) (c : ℝ) : A (fun X => v X-c) = A v - vol (N-d)/vol N*c := by
    simp only [A,expectation,mul_sub,sum_sub_distrib,← sum_mul,sum_density,one_mul,
      sum_const,nsmul_eq_mul,sub_div]
    rw [div_mul_eq_mul_div]
    rfl
  have lin (v : Fin 4 → Bits → ℝ) : A (fun X => ∑ j, v j X) = ∑ j, A (v j) := by
    simp only [A,expectation,mul_sum,← sum_div]
    apply congrArg (· / vol N)
    rw [sum_comm (s := univ) (t := cube 0 (N-d))]
    exact sum_congr rfl fun _ _ => sum_comm
  have eq : demand N d h (probe d a l t i) = A (probe d a l t i) / vol d := by
    unfold demand A
    rw [div_div,mul_comm (vol N)]
  rw [eq]
  unfold probe
  let u := fun X => |empirical d X i - a i|
  let v := fun j X => l j * (empirical d X j - a j)
  rw [mul (vol d*t) (fun X => u X + ∑ j, v j X), mul_assoc,
    mul_div_cancel_left₀ _ (vol_pos d).ne',add u (fun X => ∑ j, v j X),lin v]
  refine congrArg (t * ·) (congrArg (deviation N d h a i + ·) (sum_congr rfl fun j _ => ?_))
  unfold v
  rw [mul (l j) (fun X => empirical d X j - a j),sub (fun X => empirical d X j) (a j)]
  rfl

end
end DiamondDimerizationEntropy.PairGraph
