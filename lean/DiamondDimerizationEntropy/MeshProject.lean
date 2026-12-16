module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshProject.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshPenalty

/-! Conditional expectation for a finite partition, without any
assumption on the sizes of its nonempty cells. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G I : Type} [Fintype G] [DecidableEq I] {π : G → I} {f g : G → ℝ}

def cluster (π : G → I) (z : G) := univ.filter fun p => π p = π z

def project (π : G → I) (f : G → ℝ) (z : G) := 𝔼 p ∈ cluster π z, f p

def ByCell (π : G → I) (g : G → ℝ) := ∀ p z, π p = π z → g p = g z

theorem cluster_ne (π : G → I) (z : G) : (cluster π z).Nonempty :=
  ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem byCell (π : G → I) (f : G → ℝ) : ByCell π (project π f) := by
  intro p z e
  simp only [project,cluster,e]

theorem project_bound {C : ℝ} (π : G → I) (h : ∀ p, |f p| ≤ C) (z : G) :
    |project π f z| ≤ C :=
  (abs_expect_le _ _).trans (expect_le (cluster_ne π z) fun p _ => h p)

theorem project_chord (π : G → I) (r : ℝ) (f g : G → ℝ) :
    project π (chord r f g) = chord r (project π f) (project π g) := by
  funext z
  simp only [project,chord,expect_add_distrib,← mul_expect]

theorem project_sub (π : G → I) (f g : G → ℝ) :
    project π (f-g) = project π f - project π g := by
  funext z
  simp only [project,Pi.sub_apply,expect_sub_distrib]

theorem project_cont (π : G → I) : Continuous (project π) := by
  unfold project
  apply continuous_pi
  intro z
  simp only [expect_eq_sum_div_card]
  fun_prop

theorem dot_project (π : G → I) (f g : G → ℝ) : dot g (project π f) = dot (project π g) f := by
  simp only [dot,project,expect_eq_sum_div_card]
  congr 1
  simp only [cluster,sum_filter,sum_div,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun z _ => ?_
  by_cases h : π p = π z
  · simp only [h,ite_true]
    ring
  simp [h,Ne.symm h]

omit [Fintype G] [DecidableEq I] in
theorem ByCell.sub (a : ByCell π f) (b : ByCell π g) : ByCell π (f-g) :=
  fun p z e => by simp only [Pi.sub_apply,a _ _ e,b _ _ e]

theorem ByCell.project (a : ByCell π g) : Mesh.project π g = g := by
  funext z
  refine (expect_congr rfl fun p hp => a p z (mem_filter.mp hp).2).trans ?_
  exact expect_const (cluster_ne _ _) _

theorem ByCell.dot (a : ByCell π g) (f : G → ℝ) : Mesh.dot g (Mesh.project π f) = Mesh.dot g f := by
  rw [dot_project,a.project]

theorem project_mean (π : G → I) (f : G → ℝ) : (𝔼 p, project π f p) = 𝔼 p, f p := by
  have h : ByCell π (fun _ => 1) := fun _ _ _ => rfl
  simpa only [dot,one_mul] using h.dot f

end
end DiamondDimerizationEntropy.Mesh
