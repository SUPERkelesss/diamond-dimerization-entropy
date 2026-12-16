module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairAverage.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairPolicy
public import DiamondDimerizationEntropy.GridErase
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

variable (D : Finset Cell) (f g : Tilt)

def mean : (Twins diamond D → ℝ) →ₗ[ℝ] ℝ where
  toFun V := ∑ z, pairLaw diamond D f g z * V z
  map_add' V W := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c V := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_apply (V : Twins diamond D → ℝ) :
    mean D f g V = ∑ z, pairLaw diamond D f g z * V z := rfl

theorem mean_const (c : ℝ) : mean D f g (fun _ => c) = c := by
  rw [mean_apply,← sum_mul,sum_pairLaw,one_mul]

theorem mean_mono {V W : Twins diamond D → ℝ} (h : ∀ z, V z ≤ W z) :
    mean D f g V ≤ mean D f g W :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (pairLaw_pos diamond D f g z).le

theorem mean_add (V W : Twins diamond D → ℝ) :
    mean D f g (fun z => V z + W z) = mean D f g V + mean D f g W :=
  map_add (mean D f g) V W

theorem mean_sub (V W : Twins diamond D → ℝ) :
    mean D f g (fun z => V z - W z) = mean D f g V - mean D f g W :=
  map_sub (mean D f g) V W

theorem mean_mul (c : ℝ) (V : Twins diamond D → ℝ) :
    mean D f g (fun z => c * V z) = c * mean D f g V :=
  map_smul (mean D f g) c V

theorem mean_sum {ι : Type*} (S : Finset ι) (V : ι → Twins diamond D → ℝ) :
    mean D f g (fun z => ∑ i ∈ S, V i z) = ∑ i ∈ S, mean D f g (V i) := by
  simp only [mean_apply,mul_sum]
  rw [sum_comm]

theorem mean_mark (S : Finset Cell) (E : Cell → Twins diamond D → Prop)
    [∀ i, DecidablePred (E i)] :
    mean D f g (fun z => ∑ i ∈ S, if E i z then (1:ℝ) else 0) =
      ∑ i ∈ S, LocalEdit.freq (pairLaw diamond D f g) (E i) := by
  rw [mean_sum D f g S (fun i z => if E i z then 1 else 0)]
  simp only [mean_apply,LocalEdit.freq,mul_ite,mul_one,mul_zero]

end
end DiamondDimerizationEntropy.PairGraph
