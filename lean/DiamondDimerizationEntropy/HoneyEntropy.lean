module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyEntropy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyEnvelope
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The fixed-current entropy on the entire saturated triangle. The
field (0,0,log 2,0) pins a vertex, fixing the constant in the primitive. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open PairGraph Real Set Lobachevsky
noncomputable section
variable {a b : Tilt}

private theorem pin : value 1 1 (log 2) = log 2 := by
  have eq : height 1 1 (log 2) = fun _ => log 2 := by
    funext t
    have h : amp 1 1 t ≤ 2 := by
      have l := norm_add_le (1 : ℂ) (Complex.exp (2*(π:ℂ)*Complex.I*t))
      simpa [amp,Complex.norm_exp,Complex.mul_re,Complex.mul_im,one_add_one_eq_two] using l
    rw [height,exp_log two_pos,max_eq_left h]
  rw [value,eq,intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem pin_mem : (![0,0,1,0] : Tilt) ∈ face := by
  refine ⟨⟨fun i => ?_,?_⟩,rfl⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]; norm_num

private theorem pinned_zero : entropy ![0,0,1,0] = 0 := by
  have h := face_bound ![0,0,log 2,0] pin_mem
  rw [face_integral,work,Fin.sum_univ_four] at h
  simp [pin] at h
  exact le_antisymm h (entropy_nonneg pin_mem.1)

/-- Entropy per two-site cell, with the normalization
`f(t) = Λ(π t)/π`. No supporting field is assumed for the given current. -/
theorem face_entropy (ha : a ∈ face) :
    entropy a = f (a 0) + f (a 1) + f (a 2) := by
  have m : OpenFace ![1/3,1/3,1/3,0] := by
    refine ⟨⟨⟨fun i => ?_,?_⟩,rfl⟩,fun i ne => ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]; norm_num
    · fin_cases i <;> first | exact (ne rfl).elim | norm_num
  have e := (difference_eq ha m).symm.trans (difference_eq pin_mem m)
  simpa [pinned_zero,lobSum,f_zero,f_one,sub_eq_zero] using e

/-- If a midpoint is in the open triangle, equality in the entropy
inequality would give two different maximizers of the same sine field. -/
theorem face_strict (ha : a ∈ face) (hb : b ∈ face) (ne : a ≠ b)
    (hm : OpenFace (midpoint a b)) :
    (entropy a+entropy b)/2 < entropy (midpoint a b) := by
  let h := sineField (midpoint a b)
  have e : entropy (midpoint a b) + work h (midpoint a b) = faceScore h := (sine_winner hm).2
  have w : work h (midpoint a b) = (work h a+work h b)/2 := by
    rw [show PairGraph.midpoint a b = mix (1/2) (1/2) a b by
          funext i; unfold PairGraph.midpoint mix; ring,
      work_mix]
    ring
  have l := face_bound h ha
  have r := face_bound h hb
  by_contra! no
  exact ne (face_unique h a b ⟨ha,by linarith⟩ ⟨hb,by linarith⟩)

end
end DiamondDimerizationEntropy.Honey
