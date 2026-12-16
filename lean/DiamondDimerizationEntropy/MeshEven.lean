module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshEven.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshAverage
public import DiamondDimerizationEntropy.MeshSecond

/-! Symmetric smoothing along just the slow axis, including the
second-difference reward estimate. No control on the original trace
oscillation is needed. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {T m l : ℕ} {σ : ℕ → Bool}
  {U : Flow G} {f : G → ℝ} {C : ℝ}

theorem sym_body (m : ℕ) (x : G) (f : G → ℝ) (p : G) :
    symmetric m x f p = (running m x f p + running m (-x) f p)/2 := by
  simp only [symmetric,chord]
  ring

theorem sym_step (hm : 0 < m) (x : G) (h : ∀ p, |f p| ≤ C) (p : G) :
    |symmetric m x f (p+x) - symmetric m x f p| ≤ 2*C/m := by
  have a := running_step hm x h p
  have b := running_step hm (-x) h (p+x)
  rw [add_neg_cancel_right] at b
  rw [sym_body,sym_body,abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

def evenFlow (m : ℕ) (x : G) (U : Flow G) :=
  blend (1/2) (moving (range m) (fun n => n • x) U)
    (moving (range m) (fun n => n • (-x)) U)

theorem Sealed.evenFlow (u : Sealed x y 1 σ T U) (hm : 0 < m) (z : G) :
    Sealed x y 1 σ T (Mesh.evenFlow m z U) :=
  (u.moving (nonempty_range_iff.mpr hm.ne') _).blend
    (u.moving (nonempty_range_iff.mpr hm.ne') _) (by norm_num) (by norm_num)

variable [Fintype G]

theorem run_gain (m : ℕ) (x : G) (U : Flow G) (f : G → ℝ) :
    gain (moving (range m) (fun n => n • x) U) f = dot (running m (-x) f) (U.b 0) := by
  rw [moving_gain,dot]
  simp only [running,dot,slide,smul_neg,expect_mul]
  rw [expect_comm]

theorem even_gain (m : ℕ) (x : G) (U : Flow G) (f : G → ℝ) :
    gain (evenFlow m x U) f = dot (symmetric m x f) (U.b 0) := by
  rw [evenFlow,blend_gain,run_gain,run_gain,neg_neg]
  simp only [dot,sym_body,mul_expect,← expect_add_distrib]
  refine expect_congr rfl fun _ _ => ?_
  ring

theorem even_energy (u : Sealed x y 1 σ T U) (hm : 0 < m) (z : G) :
    energy (evenFlow m z U) σ T ≤ energy U σ T := by
  have ne := nonempty_range_iff.mpr hm.ne'
  refine (blend_energy (u.moving ne (fun n => n • z)).ok (u.moving ne
    (fun n => n • (-z))).ok (by norm_num) (by norm_num)).trans ?_
  linarith only [moving_energy u.ok ne (fun n => n • z),moving_energy u.ok ne (fun n => n • (-z))]

theorem even_value (N : ℕ) (u : Sealed x y 1 σ T U) (hm : 0 < m) (hl : 0 < l)
    (b : gap (slide y f) f ≤ C) :
    net N U σ T (running l y f) ≤
      net N (evenFlow m y U) σ T (running l y f) + m*m*C/l := by
  have e : dot (running l y f) (U.b 0) - dot (symmetric m y (running l y f)) (U.b 0) ≤
      m*m*C/l := by
    rw [dot,dot,← expect_sub_distrib]
    refine le_trans ?_ (symmetric_error hl hm y f b)
    refine expect_le_expect fun p _ => ?_
    rw [← sub_mul,abs_sub_comm]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((u.base p).trans (by norm_num))
  rw [net,net,even_gain]
  change gain U _ - _ ≤ _ at e
  linarith only [e,div_le_div_of_nonneg_right (even_energy u hm y) (Nat.cast_nonneg (α := ℝ) N)]

end
end DiamondDimerizationEntropy.Mesh
