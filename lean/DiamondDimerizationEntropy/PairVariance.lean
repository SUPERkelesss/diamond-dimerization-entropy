module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairVariance.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairExterior
public import DiamondDimerizationEntropy.PairDarts
public import DiamondDimerizationEntropy.DartStability
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Trail
noncomputable section

variable (D : Finset Cell) {q : Double} {d : Labels}

def strength (r : Routing diamond D q d) (n : ℕ) :=
  ∑ x ∈ darts diamond D, (avg (turn diamond D r) (rise q) n x)^2

variable (r : Routing diamond D q d) (n : ℕ)
include r

theorem strength_range : 0 ≤ strength D r n ∧ strength D r n ≤ 16*D.card := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  unfold strength
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_) ?_
  · have b := avg_bound (turn diamond D r) (rise q) (rise_bound q) n x
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) b 2
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast darts_card diamond D

theorem defect_energy :
    (∑ x ∈ D, (PairGraph.defect D r n x)^2) ≤
      4*(strength D r n - strength D r (2*n)) := by
  let T := turn diamond D r
  let f := smooth T (rise q) n
  have sub : D.image upDart ⊆ darts diamond D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(mem_edges _ _ _).mpr (.inl hy),mem_univ _⟩
  have inj : Function.Injective upDart := fun _ _ e => congrArg (fun x : Dart => x.1.1) e
  calc
    _ = ∑ x ∈ D.image upDart, (f ((T^n) x) - f x)^2 := by
      rw [sum_image inj.injOn]
      simp only [PairGraph.defect,sq_abs]
      rfl
    _ ≤ ∑ x ∈ darts diamond D, (f ((T^n) x) - f x)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := stability T _ (darts_preserve diamond D r) (rise q) n

theorem defect_total {ε : ℝ} (he : 0 < ε) :
    (∑ x ∈ D, PairGraph.defect D r n x) ≤
      ε*D.card + (strength D r n - strength D r (2*n))/ε := by
  have aux : (∑ x ∈ D, 4*ε*PairGraph.defect D r n x) ≤
      ∑ x ∈ D, ((PairGraph.defect D r n x)^2 + 4*ε^2) :=
    sum_le_sum fun x _ => by linarith only [sq_nonneg (PairGraph.defect D r n x - 2*ε)]
  rw [← mul_sum, sum_add_distrib,sum_const,nsmul_eq_mul] at aux
  rw [← sub_le_iff_le_add',le_div_iff₀ he]
  linarith only [aux,defect_energy D r n]

end
end DiamondDimerizationEntropy.PairGraph
