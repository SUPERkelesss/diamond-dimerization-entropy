module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairMarginal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairAverage
public import DiamondDimerizationEntropy.PairCurrent
public import DiamondDimerizationEntropy.PairNoise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def expectation (σ : Stack) (D : Finset Cell) (h : Tilt) (F : Bits → ℝ) :=
  ∑ X : Table σ D, density σ D h X * F X.val

def totalAt (D : Finset Cell) (i : Fin 4) (X : Bits) := ∑ x ∈ D, flow X (x,i)

def centered (a : Tilt) (X : Bits) (e : Wire) := flow X e - a e.2

def scatter (D : Finset Cell) (m : ℕ) (a : Tilt) (X : Bits) :=
  ∑ x ∈ D, noise m (centered a X) x

variable (D : Finset Cell) (f g : Tilt)

private theorem factor_mean (F : Bits → Bits → ℝ) :
    mean D f g (fun z => F z.val.x z.val.y) =
      ∑ X : Table diamond D, ∑ Y : Table diamond D,
        density diamond D f X * density diamond D g Y * F X.val Y.val := by
  rw [mean_apply]
  refine (sum_twins diamond D (fun X Y => Real.exp (energy D f X + energy D g Y) /
    ratio diamond D f g * F X Y)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  have p := part_pos diamond D f
  have q := part_pos diamond D g
  rw [Real.exp_add,ratio,density,density]
  field_simp

theorem marginal_left (F : Bits → ℝ) :
    mean D f g (fun z => F z.val.x) = expectation diamond D f F := by
  rw [factor_mean D f g (fun X _ => F X)]
  simp only [← sum_mul,← mul_sum,sum_density,mul_one,expectation]

theorem marginal_right (F : Bits → ℝ) :
    mean D f g (fun z => F z.val.y) = expectation diamond D g F := by
  rw [factor_mean D f g (fun _ Y => F Y),sum_comm]
  simp only [← sum_mul,sum_density,one_mul,expectation]

theorem mean_net :
    mean D f g (fun z => net D z.val) =
      expectation diamond D f (totalAt D 3) - expectation diamond D g (totalAt D 3) := by
  rw [← marginal_left D f g,← marginal_right D f g,← mean_sub]
  simp only [net,totalAt,sum_sub_distrib]

theorem mean_noise (m : ℕ) (a b : Tilt) :
    mean D f g (fun z => ∑ x ∈ D, fluct m (fun i => (a i+b i)/2) z.val.level x) ≤
      expectation diamond D f (scatter D m a) + expectation diamond D g (scatter D m b) := by
  rw [← marginal_left D f g,← marginal_right D f g,← mean_add]
  apply mean_mono
  intro z
  have eq : load z.val.level - profile (fun i => (a i+b i)/2) =
      centered a z.val.x + centered b z.val.y := by
    rw [level_load]
    funext e
    simp only [Pi.add_apply,Pi.sub_apply,profile,centered]
    ring
  simp only [fluct,eq,scatter,← sum_add_distrib]
  exact sum_le_sum fun x _ => noise_add m _ _ x

end
end DiamondDimerizationEntropy.PairGraph
