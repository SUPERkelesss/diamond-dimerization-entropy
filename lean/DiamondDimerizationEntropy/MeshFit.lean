module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshFit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshProject
public import DiamondDimerizationEntropy.MeshSupport

/-! Weighted squared errors in arbitrary cell averages are quadratic
penalties with an explicit gradient constant on each cell. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G I : Type} [Fintype G] [DecidableEq I] {π : G → I} {w : G → ℝ}

def fit (π : G → I) (target w : G → ℝ) (hw : ByCell π w) (nn : ∀ p, 0 ≤ w p) :
    Penalty G where
  cost b := 𝔼 p, w p * (project π b p - project π target p)^2
  grad b p := 2 * w p * (project π b p - project π target p)
  cont := by
    simp only [expect_eq_sum_div_card]
    have c := project_cont π
    fun_prop
  quad u v := by
    let a := fun p => 2 * w p * (project π u p - project π target p)
    have e : ByCell π a := by
      intro p z h
      simp only [a,hw p z h,byCell π u p z h,byCell π target p z h]
    refine ⟨𝔼 p, w p * (project π v p - project π u p)^2,
      expect_nonneg fun p _ => mul_nonneg (nn p) (sq_nonneg _),fun r => ?_⟩
    rw [project_chord,← e.dot,project_sub,dot,mul_expect,mul_expect,← expect_add_distrib,
      ← expect_add_distrib]
    refine expect_congr rfl fun p _ => ?_
    simp only [a,chord,Pi.sub_apply]
    ring

def regularizer (π : G → I) (r : ℝ) (h : 0 ≤ r) : Penalty G :=
  fit π 0 (fun _ => r) (fun _ _ _ => rfl) (fun _ => h)

variable {r : ℝ}

theorem regularizer_cost (π : G → I) (h : 0 ≤ r) (b : G → ℝ) :
    (regularizer π r h).cost b = r * 𝔼 p, (project π b p)^2 := by
  have e : project π 0 = 0 := ByCell.project (fun _ _ _ => rfl)
  simp only [regularizer,fit,e,Pi.zero_apply,sub_zero,← mul_expect]

theorem regularizer_grad (π : G → I) (h : 0 ≤ r) (b : G → ℝ) (p : G) :
    (regularizer π r h).grad b p = 2*r*project π b p := by
  have e : project π 0 = 0 := ByCell.project (fun _ _ _ => rfl)
  simp only [regularizer,fit,e,Pi.zero_apply,sub_zero]

theorem regularizer_bound [Nonempty G] (π : G → I) (h : 0 ≤ r) {b : G → ℝ}
    (a : ∀ p, |b p| ≤ 1) : 0 ≤ (regularizer π r h).cost b ∧
    (regularizer π r h).cost b ≤ r := by
  rw [regularizer_cost]
  refine ⟨mul_nonneg h (expect_nonneg fun _ _ => sq_nonneg _),mul_le_of_le_one_right h
    (expect_le univ_nonempty fun p _ => ?_)⟩
  exact (sq_le_one_iff_abs_le_one _).mpr ((project_bound π a p).trans (by norm_num))

end
end DiamondDimerizationEntropy.Mesh
