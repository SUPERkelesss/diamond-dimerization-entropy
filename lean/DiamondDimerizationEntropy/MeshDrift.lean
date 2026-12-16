module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshDrift.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshFit
public import DiamondDimerizationEntropy.MeshOrder

/-! Quantitative order estimate. Outside the changed cells the
regularizer converts the positive-part test into a squared discrepancy.
Conservation then bounds both sides of the trace difference. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G I : Type} [Fintype G] [DecidableEq I] {π : G → I}
  {f g u v : G → ℝ} {r δ η : ℝ}

def changed (f g : G → ℝ) (p : G) := if f p = g p then (0:ℝ) else 1

def extent (f g : G → ℝ) := 𝔼 p, changed f g p

omit [Fintype G] in
theorem changed_nonneg (f g : G → ℝ) (p) : 0 ≤ changed f g p := by
  unfold changed
  split <;> norm_num

omit [Fintype G] in
private theorem correction (hr : 0 ≤ r) (h : g ≤ f) {p : G} {a b D : ℝ}
    (ha : a ≤ 1) (hb : -1 ≤ b) (hd : D ≤ 2) :
    2*r*max (a-b) 0 * D ≤ max ((g p-2*r*b)-(f p-2*r*a)) 0 * D + 8*r*changed f g p := by
  have m : 0 ≤ 2*r := by positivity
  have e : max ((g p-2*r*b)-(f p-2*r*a)) 0 ≤ 2*r*max (a-b) 0 := by
    rw [max_le_iff]
    exact ⟨by linarith only [h p,mul_le_mul_of_nonneg_left (le_max_left (a-b) 0) m],
      mul_nonneg m (le_max_right _ _)⟩
  rw [changed]
  split
  next he =>
    rw [he,show g p-2*r*b-(g p-2*r*a) = 2*r*(a-b) by ring,
      mul_max_of_nonneg _ _ m,mul_zero,mul_zero,add_zero]
  rw [mul_one,← sub_le_iff_le_add',← sub_mul]
  refine (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr e)).trans ?_
  have k : max (a-b) 0 ≤ 2 := max_le (by linarith) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left k m,le_max_right ((g p-2*r*b)-(f p-2*r*a)) 0]

theorem project_drift [Nonempty G] (hr : 0 < r) (h : g ≤ f)
    (hu : ∀ p, |u p| ≤ 1) (hv : ∀ p, |v p| ≤ 1) (m : (𝔼 p, (u-v) p) = 0)
    (e : dot (fun p => max ((g p - 2*r*project π v p) - (f p - 2*r*project π u p)) 0)
      (u-v) ≤ η) :
    r*δ*gap (project π u) (project π v) ≤ r*δ^2 + η + 8*r*extent f g := by
  let d := project π u - project π v
  let w := fun p => 2*r*max (d p) 0
  have a : ByCell π w := by
    intro p z eq
    simp only [w,d,Pi.sub_apply,byCell π u p z eq,byCell π v p z eq]
  have b : dot w (u-v) ≤ η + 8*r*extent f g := by
    refine le_trans ?_ (add_le_add_left e _)
    rw [dot,dot,extent,mul_expect,← expect_add_distrib]
    refine expect_le_expect fun p _ => correction hr.le h (abs_le.mp (project_bound π hu p)).2
      (abs_le.mp (project_bound π hv p)).1 ?_
    change u p - v p ≤ 2
    linarith only [(abs_le.mp (hu p)).2,(abs_le.mp (hv p)).1]
  rw [← a.dot,project_sub] at b
  have md : (𝔼 p, d p) = 0 := by
    unfold d
    rw [← project_sub,project_mean,m]
  have l (p) : r*δ*|d p| + r*δ*d p ≤ r*δ^2 + w p*d p := by
    unfold w
    rcases le_total 0 (d p) with k|k
    · rw [abs_of_nonneg k,max_eq_left k]
      linarith only [mul_nonneg hr.le (sq_nonneg (δ-d p)),mul_nonneg hr.le (sq_nonneg (d p))]
    rw [abs_of_nonpos k,max_eq_right k]
    linarith only [mul_nonneg hr.le (sq_nonneg δ)]
  have t := expect_le_expect (s := univ) fun p _ => l p
  simp only [expect_add_distrib,← mul_expect,md,Fintype.expect_const,mul_zero,add_zero] at t
  change r*δ*(𝔼 p, |d p|) ≤ _
  change dot w d ≤ _ at b
  rw [dot] at b
  linarith only [t,b]

end
end DiamondDimerizationEntropy.Mesh
