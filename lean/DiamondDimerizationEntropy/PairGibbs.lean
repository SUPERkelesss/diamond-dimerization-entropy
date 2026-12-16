module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairGibbs.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairCount
public import DiamondDimerizationEntropy.PairLevel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section
variable (σ : Stack) (D : Finset Cell)

abbrev Tilt := Fin 4 → ℝ

def energy (h : Tilt) (X : Bits) : ℝ :=
  ∑ x ∈ D, ∑ i : Fin 4, h i * flow X (x,i)

def part (h : Tilt) : ℝ := ∑ X : Table σ D, Real.exp (energy D h X.val)

def density (h : Tilt) (X : Table σ D) := Real.exp (energy D h X.val) / part σ D h

def joint (f g : Tilt) (z : Pair) :=
  Real.exp (energy D f z.x + energy D g z.y)

def ratio (f g : Tilt) : ℝ := 2^(nodes D).card * (part σ D f * part σ D g)

def pairLaw (f g : Tilt) (z : Twins σ D) := joint D f g z.val / ratio σ D f g

theorem part_pos (h : Tilt) : 0 < part σ D h :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem ratio_pos (f g : Tilt) : 0 < ratio σ D f g := by
  have p := part_pos σ D f
  have q := part_pos σ D g
  unfold ratio
  positivity

theorem sum_joint (f g : Tilt) :
    (∑ z : Twins σ D, joint D f g z.val) = ratio σ D f g := by
  rw [show (∑ z : Twins σ D, joint D f g z.val) =
      2^(nodes D).card * ∑ X : Table σ D, ∑ Y : Table σ D,
        Real.exp (energy D f X.val + energy D g Y.val) from
          sum_twins σ D (fun X Y => Real.exp (energy D f X + energy D g Y))]
  simp only [ratio,part,sum_mul_sum,Real.exp_add]

theorem sum_density (h : Tilt) : ∑ X, density σ D h X = 1 := by
  unfold density
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (part_pos σ D h).ne'

theorem sum_pairLaw (f g : Tilt) : ∑ z, pairLaw σ D f g z = 1 := by
  unfold pairLaw
  simp only [div_eq_mul_inv,← sum_mul,sum_joint]
  rw [← div_eq_mul_inv]
  exact div_self (ratio_pos σ D f g).ne'

theorem pairLaw_pos (f g : Tilt) (z : Twins σ D) : 0 < pairLaw σ D f g z :=
  div_pos (Real.exp_pos _) (ratio_pos σ D f g)
end

end DiamondDimerizationEntropy.PairGraph
